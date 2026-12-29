"""Enumerate all three-cycle one-cluster shapes and second letters for m < 6."""
from collections import deque
from itertools import product


def threshold(a, b):
    full = tuple(range(len(a)))
    queue = deque([(full, 0)])
    seen = {full}
    while queue:
        states, distance = queue.popleft()
        if len(states) == 1:
            return distance
        for f in (a, b):
            image = tuple(sorted({f[x] for x in states}))
            if image not in seen:
                seen.add(image)
                queue.append((image, distance + 1))
    return 0


def check(m):
    # Order off-cycle states by depth so each parent has a smaller label.
    shapes = [(1, 2, 0) + parents
              for parents in product(*(range(i) for i in range(3, m)))]
    best = 0
    count = 0
    for a in shapes:
        for b in product(range(m), repeat=m):
            count += 1
            length = threshold(a, b)
            if length > best and len(set(b)) >= m-1:
                witness = (a, b)
            best = max(best, length)
    assert threshold(*witness) == best
    assert all(len(set(f)) >= m-1 for f in witness)
    print(m, count, best, witness)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    for m in (3, 4, 5):
        check(m)
