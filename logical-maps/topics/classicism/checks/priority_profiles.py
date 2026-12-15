"""Finite checks on the priority stack. The unbounded proof is in verification/priority-profiles/."""

from itertools import product


def check(cutoff=2, width=4, depth=5):
    # A state is the stack from bottom to top, or None for the full absorbing state.
    # None as a letter's label means return.
    letters = list(product(range(cutoff + 2), [None, *range(width)]))

    def move(stack, index, label):
        if stack is None or index > (stack[-1][0] if stack else cutoff):
            return stack
        if label is not None:
            return (*stack, (index, label))
        if stack and stack[-1][0] == index:
            return stack[:-1]
        return None

    def passes(stack, value):
        return not (stack and len(stack) == 1 and stack[0] == (cutoff, value))

    # For the first few fixed numerals prune just their own label at each
    # base node. Higher letters stutter only where the current cutoff says so.
    states = {()}
    for _ in range(depth):
        states.update(move(s, i, n) for s in tuple(states) for i, n in letters)
    for s in states:
        for i, n in letters:
            if n is None:
                continue
            pushed = move(s, i, n)
            assert move(pushed, i, None) == s
            assert all(move(pushed, k, m) == pushed for k, m in letters if k > i)
    for value in range(width):
        assert not passes(move((), cutoff, value), value)
        safe = {()}
        for _ in range(depth):
            safe.update(move(s, i, n) for s in tuple(safe) for i, n in letters
                        if not (s == () and i == cutoff and n == value))
        assert all(passes(s, value) for s in safe)
    print(f"{len(states)} states, {width} fixed numerals, depth {depth}: OK")


if __name__ == "__main__":
    check()
