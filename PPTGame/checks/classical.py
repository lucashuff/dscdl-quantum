"""Executable optimal local responses for the selection game, paper section 2.3.

Call r, alice, bob = optimal(q) once with a prescribed Alice question.
Only alice(x) and bob(y) see game inputs. Each returns a legal answer rank.
Both callables use the same pre-agreed plan. No probability calculations.
"""
from __future__ import annotations
from functools import lru_cache
from itertools import combinations, product
from typing import NamedTuple
import selection as game


# Internally a node is a tuple of sorted (label, child) pairs. A leaf is ().
def _node(q):
    def branch(tree, i):
        if i >= 40:
            return ()
        return tuple((k, branch(tree, 3*i+d+1)) for d,k in enumerate(tree[i]))
    return tuple((k,branch(tree,0)) for k,tree in game.validate(q))


def _question(node):
    def flatten(tree):
        entries = []
        frontier = [tree]
        for _ in range(4):
            entries.extend(tuple(k for k,_ in t) for t in frontier)
            frontier = [child for t in frontier for _,child in t]
        return tuple(entries)
    return game.validate(tuple((k,flatten(t)) for k,t in node))


class _Plan(NamedTuple):
    left: tuple
    right: tuple
    children: tuple


@lru_cache(maxsize=8192)
def _pair(u):
    if not u:
        return _Plan((),(),())
    labels = dict(u)
    pivot, default = u[0]
    # The first child fills all labels outside the prescribed subset.
    children = tuple(_pair(labels.get(k,default)) for k in range(2*len(u)-1))
    v = tuple((k,p.right) for k,p in enumerate(children)
              if k == pivot or k not in labels)
    return _Plan(u,v,children)


def _path(plan, side, x):
    if not x:
        return ()
    for d,(k,t) in enumerate(x):
        if t != plan.children[k][side]:
            break
    else:
        target = dict(plan[side])
        pivot = plan.left[0][0]
        d = next((j for j,(k,_) in enumerate(x) if k not in target), None)
        if d is None:
            d = next(j for j,(k,_) in enumerate(x) if k == pivot)
    k,t = x[d]
    return (d,) + _path(plan.children[k],side,t)


def _answer(plan, side, x):
    d,i,j,k,l = _path(plan,side,_node(x))
    return 81*d + 27*i + 9*j + 3*k + l


def optimal(q):
    """Return the paired question and the two fixed, local response functions."""
    plan = _pair(_node(q))
    return (_question(plan.right),lambda x: _answer(plan,0,x),lambda y: _answer(plan,1,y))


def _small(branches):
    if not branches:
        return [()]
    m = branches[0]
    sub = _small(branches[1:])
    return [tuple(zip(S,t)) for S in combinations(range(2*m-1),m)
            for t in product(sub,repeat=m)]


def _point(node,path):
    pt = []
    for i in path:
        k,node = node[i]
        pt.append(k)
    return tuple(pt)


def test():
    # All prescribed inputs and all pairs of actual inputs in two small games.
    for sizes in ((3,), (2,2)):
        questions = _small(sizes)
        for u in questions:
            plan = _pair(u)
            if plan.right not in questions:
                raise ArithmeticError("missing paired question")
            left = {x:_point(x,_path(plan,0,x)) for x in questions}
            right = {y:_point(y,_path(plan,1,y)) for y in questions}
            losses = [(x,y) for x in questions for y in questions if left[x] == right[y]]
            if losses != [(u,plan.right)]:
                raise ArithmeticError("unexpected collision")
        print(len(questions)**3,"small-game tests with subset sizes",sizes,"passed")
    # Full-size questions with different subsets, trees, depths and branch choices.
    u = game.validate([(2*k,tuple(game.CHILDREN[(5*k+7*j+j*j)%10] for j in range(40)))
                       for k in range(121)])
    v,alice,bob = optimal(u)
    if _question(_node(u)) != u or _question(_node(v)) != v:
        raise ArithmeticError("breadth-first conversion")
    def variants(q):
        yield q
        for i,j in ((0,0),(60,1),(19,4),(107,13),(120,39)):
            k,t = q[i]
            fresh = game.CHILDREN[(1+game.CHILDREN.index(t[j]))%10]
            yield q[:i] + ((k,t[:j]+(fresh,)+t[j+1:]),) + q[i+1:]
        yield game.repeated((0,1,2))
        yield game.repeated((1,3,4),120)
    f = {x:alice(x) for x in variants(u)}
    g = {y:bob(y) for y in variants(v)}
    losses = [(x,y) for x in f for y in g if not game.win(x,y,f[x],g[y])]
    if losses != [(u,v)] or len(f) != 8 or len(g) != 8:
        raise ArithmeticError("unexpected full-size sample")
    print("Exactly one loss among 64 full-size test pairs. Its position is",
          game.position(u,alice(u)))


if __name__ == "__main__":
    test()
