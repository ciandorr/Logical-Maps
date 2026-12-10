// NODE_PATH=/path/to/node_modules node scripts/check_related_ui.cjs
// The related principles beside the readout on both diagrams: what the selection entails, excludes
// and is entailed by, nearest first, with conjectures marked; + puts a principle on the diagram, and
// on the lattice first says, correctly, how many nodes it will add.
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict');
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(__dirname, '..');
const template = fs.readFileSync(path.join(root, 'viewer/template.html'), 'utf8');
const certificate = {source_id: 'paper', lean: 'none'};
const rule = (id, premises, conclusion, status = 'proved') => ({id, premises, conclusion, status, certificate});
// a ⇒ b ⇒ c below a; e ⇒ d ⇒ a above it; h ≡ a; g is incompatible with a; a ⇒ f only by conjecture.
const data = {
  topic: {id: 'related', title: 'Related', background: [], source_catalog: [{id: 'paper', name: 'Paper', kind: 'published-paper'}]},
  principles: ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'].map(id => ({id, name: id.toUpperCase(), statement: 'Definition of ' + id.toUpperCase()})),
  results: [rule('ab', ['a'], 'b'), rule('bc', ['b'], 'c'), rule('da', ['d'], 'a'), rule('ed', ['e'], 'd'),
    rule('ah', ['a'], 'h'), rule('ha', ['h'], 'a'), rule('ag', ['a', 'g'], false), rule('af', ['a'], 'f', 'conjectured')],
  models: [{id: 'm', name: 'Model', status: 'proved', satisfies: ['a', 'b', 'c', 'h'], violates: ['d', 'e', 'g'], certificate},
    {id: 'n', name: 'Other model', status: 'proved', satisfies: ['c', 'g'], violates: ['a', 'b'], certificate}]
};
const errors = [], vc = new VirtualConsole(); vc.on('jsdomError', error => errors.push(String(error)));
const dom = new JSDOM(template.replace('/*__PMAP_DATA__*/null', () => JSON.stringify(data)), {
  url: 'https://maps.example/', runScripts: 'dangerously', pretendToBeVisual: true, virtualConsole: vc,
  beforeParse(w) { w.SVGElement.prototype.setPointerCapture = () => {}; }
});
const w = dom.window, d = w.document;
const sleep = ms => new Promise(r => setTimeout(r, ms));
const rows = (el, col) => [...el.querySelectorAll('.related-col')[col].querySelectorAll('li:not(.empty):not(.related-sub)')];
const names = (el, col) => rows(el, col).map(li => li.querySelector('[data-open-principle]').dataset.openPrinciple);
(async () => {
  try {
    // On the graph.
    w.eval("showTab('graph'); select({type: 'principle', id: 'a'})");
    const graphRelated = d.getElementById('graph-related');
    assert.equal(graphRelated.hidden, false, 'Open by default with a principle selected');
    assert.ok(d.getElementById('graph-details').classList.contains('with-related'), 'The pane makes room beside the readout');
    assert.deepEqual(names(graphRelated, 0), ['b', 'f', 'c', 'g'], 'Follows nearest first, conjectures after proofs at the same depth, then the excluded');
    assert.deepEqual(names(graphRelated, 1), ['d', 'e'], 'Implies nearest first');
    assert.ok(!names(graphRelated, 0).includes('h') && !names(graphRelated, 1).includes('h'), 'Equivalents are left to the readout');
    const row = id => [...graphRelated.querySelectorAll('li')].find(li => li.querySelector(`[data-open-principle="${id}"]`));
    assert.ok(row('f').querySelector('.conj-mark'), 'A conjectured entailment is marked');
    assert.ok(!row('b').querySelector('.conj-mark'), 'A proved one is not');
    assert.ok(row('c').classList.contains('step'), 'A further step is set apart');
    assert.match(graphRelated.querySelector('.related-sub').textContent, /Excluded/);
    // The name opens the page and does not add; + adds and keeps the selection.
    w.eval("state.excluded.add('b'); repaintGraph()");
    assert.ok(row('b').querySelector('[data-related-add]'), 'A hidden principle can be added');
    row('b').querySelector('[data-related-add]').click();
    assert.equal(w.eval("state.excluded.has('b')"), false, '+ shows it on the graph');
    assert.deepEqual(JSON.parse(w.eval('JSON.stringify(expressionLiterals(state.focus))')), ['a'], 'The selection stays');
    assert.equal(row('b').querySelector('[data-related-add]').textContent, '–', 'Now offered for removal');
    row('b').querySelector('[data-related-add]').click();
    assert.equal(w.eval("state.excluded.has('b')"), true, '– hides it again');
    assert.equal(row('b').querySelector('[data-related-add]').textContent, '+');
    row('b').querySelector('[data-related-add]').click();
    // The toggle on the legend hides the column and is remembered.
    const toggle = () => d.querySelector('#relation-legend [data-related-toggle]');
    assert.equal(toggle().getAttribute('aria-pressed'), 'true');
    toggle().click();
    assert.equal(graphRelated.hidden, true);
    assert.ok(!d.getElementById('graph-details').classList.contains('with-related'));
    assert.equal(w.localStorage.getItem('logical-maps-related-open'), '0');
    toggle().click();
    assert.equal(graphRelated.hidden, false);
    // A joint selection: what follows from both, and what implies both.
    w.eval("select({type: 'selection', premises: ['b', 'c']})");
    assert.deepEqual(names(graphRelated, 1), ['a', 'h', 'd', 'e'], 'Implies every selected principle, nearest first');

    // On the lattice: + reports the nodes it would add, and adds exactly that many.
    w.eval("showTab('lattice'); lattice.shown = ['a']; renderLatticeFilters(); renderLattice(); select({type: 'principle', id: 'a'})");
    const latRelated = d.getElementById('lat-related');
    assert.equal(latRelated.hidden, false);
    await sleep(200);
    for (const id of ['b', 'd', 'g']) {
      const li = [...latRelated.querySelectorAll('li')].find(li => li.querySelector(`[data-open-principle="${id}"]`));
      const predicted = Number(li.querySelector('.cost').textContent.replace('+', ''));
      const before = w.eval('lattice.nodes.length');
      li.querySelector('[data-related-add]').click();
      assert.equal(w.eval('lattice.nodes.length'), before + predicted, `Adding ${id} adds the ${predicted} nodes it said`);
      assert.ok(w.eval(`lattice.shown.includes('${id}')`));
      await sleep(200);
    }
    // And – takes each off again, removing exactly the nodes it said.
    for (const id of ['g', 'd', 'b']) {
      const li = [...latRelated.querySelectorAll('li')].find(li => li.querySelector(`[data-open-principle="${id}"]`));
      assert.equal(li.querySelector('[data-related-add]').textContent, '–');
      const predicted = Number(li.querySelector('.cost').textContent.replace('−', ''));
      const before = w.eval('lattice.nodes.length');
      li.querySelector('[data-related-add]').click();
      assert.equal(w.eval('lattice.nodes.length'), before - predicted, `Removing ${id} removes the ${predicted} nodes it said`);
      assert.ok(!w.eval(`lattice.shown.includes('${id}')`));
      await sleep(200);
    }
    assert.deepEqual(errors, []);
    console.log('PASS: related principles list, order, marks, add, toggle and lattice node counts.');
  } catch (error) { console.error(error); process.exitCode = 1; }
  finally { w.close(); }
})();
