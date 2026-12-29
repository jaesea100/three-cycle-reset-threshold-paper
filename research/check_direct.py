"""Verify the small reset certificates as data using only Python."""
from pathlib import Path
import json
from itertools import product

def phase(x):
    return x if x < 3 else (4-x) % 3


def down(x, k):
    if x > k + 2:
        return x - k
    return (phase(x) + k) % 3

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

data = json.loads(Path(__file__).with_name("reset_trees.json").read_text())

checked = set()
leaves = 0

def verify(p, node, box):
    global leaves
    if len(node) == 4:
        i, v, left, right = node
        for branch, choices in [(left, box[i] & {v}), (right, box[i] - {v})]:
            verify(p, branch, box[:i] + [choices] + box[i+1:])
        return
    leaves += 1
    target, word = node
    assert word and all(type(k) is int and k >= 0 for k in word)
    assert sum(word) + len(word) - 1 <= 5*p + 2
    states = set(range(p+3))
    for k in word[:-1]:
        states = {y for x in states for y in box[down(x, k)]}
    assert {down(x, word[-1]) for x in states} <= {target}

def check(p):
    n = p+2
    labels = [down(i, p) for i in range(n+1)]
    count = 0
    for x in range(n):
        for y in range(n):
            if {labels[x], labels[y]} != {0, 1}:
                continue
            f = [2, labels[x], labels[y], 2]
            for k in range(4, n+1):
                a, b = f[down(x, n-k)], f[down(y, n-k)]
                if a == b:
                    break
                f.append(3-a-b)
            else:
                for j in range(n):
                    if labels[j] == 2:
                        box = [{n}, {x}, {y}, {j}]
                        box.extend({i for i in range(n+1) if labels[i] == t} for t in f[4:])
                        key = f"{p}_{x}_{y}_{j}"
                        assert key not in checked
                        checked.add(key)
                        verify(p, data[key], box)
                        count += 1
    assert count == [4, 8, 12, 12, 18, 24, 24, 32, 40][p-3]
    print(p, count)

def equal(h, x):
    n = 2*h+2
    phases = [phase(i) for i in range(n+1)]
    base = [x, phases[n], h+2 if x == 2 else 2]
    box = [{i} for i in base] + [{n}]
    for i in range(4, n+1):
        if i == h+3:
            box.append({v for v in range(n) if phases[v] == phases[n]})
        else:
            limit = h+2 if i <= h+2 else n
            box.append({v for v in range(limit+1) if phases[v] == phases[base[phases[i]]]})
    key = f"equal_{h}_{x}"
    assert key not in checked
    checked.add(key)
    verify(2*h, data[key], box)

def exceptional_tables():
    exceptions = []
    for f in product(range(3), repeat=4):
        if len(set(f[:3])) == 3:
            continue
        for s, r, e in product(range(2), range(3), range(3)):
            labels = {f[(f[x]+r) % 3] for x in range(3+s)}
            if s+e < r:
                if r != 2:
                    continue
                if 2 in f[:3+s]:
                    labels.add(f[3])
            if len(labels) == 1:
                d = labels.pop()
                if e == 0 or (e == 1 and d != 2) or (e == 2 and d == 1):
                    break
        else:
            exceptions.append(f)
    assert exceptions == [(0,2,2,0), (0,2,2,1), (2,0,0,1), (2,1,2,0),
                          (2,2,0,1), (2,2,1,0), (2,2,1,1)]
    print("Seven exceptional tables checked.")


if __name__ == "__main__":
    exceptional_tables()
    for size in range(3, 12):
        check(size)
    for h, x in [(2, 2), (2, 4), (4, 6), (5, 2), (5, 7)]:
        equal(h, x)
    print("Five equal-block trees checked.")

    assert checked == set(data)
    direct = sum(not key.startswith("equal_") for key in checked)
    equal_blocks = len(checked) - direct
    print(f"{direct} direct trees, {equal_blocks} equal-block trees, "
          f"{len(checked)} trees, {leaves} leaves.")
