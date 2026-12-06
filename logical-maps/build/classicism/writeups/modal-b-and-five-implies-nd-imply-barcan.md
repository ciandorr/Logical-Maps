# Local Modal B and the Barcan formula

Modal B is equivalent in C to $\forall p.\,\Box_{\ne}p\to\Box p$. If a true $q$ witnesses $\Box_{\ne}p$, B gives $\Box\Diamond q$; the witness supplies $\Box(\Diamond q\to p)$, so $\Box p$. Conversely, any true $q$ witnesses $\Box_{\ne}\Diamond q$, and the implication gives $\Box\Diamond q$, the instance of B.

So if also $\Box_5p\to\Box_{\ne}p$ for every $p$, then, since $\Box\le\Box_{\ne}\le\Box_5$ in C, the three operators are coextensive. Now let $F^{\sigma t}$ be a property, and suppose $\Box F(x)$ for every $x$. Then $\Box_5F(x)$ for every $x$, and [the Barcan formula for 5-necessity](../index.html#background/varieties/box5-barcan) gives $\Box_5\forall x.\,F(x)$, hence $\Box\forall x.\,F(x)$. This is the Barcan formula at every input type $\sigma$.

C proves B equivalent to ND at type $t$; Plenitude entails ND, and Functional Choice entails Plenitude, so each can replace B here. Neither premise needs to hold necessarily.

Ordinary proof by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independently checked by two other GPT-6 research agents on 26 November 2026.

## Paper references

- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, pp. 400–409, for the two operators.
