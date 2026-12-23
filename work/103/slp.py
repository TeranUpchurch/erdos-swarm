"""Heuristic minimum-diameter search by sequential LP, with a rattler test.
usage: python slp.py nmin nmax seconds_per_n seed
Local optimisation only: nothing printed here is a certified global optimum."""
import sys, time
import numpy as np
from ortools.linear_solver import pywraplp


def lp_step(X, tr):
    n = len(X)
    s = pywraplp.Solver.CreateSolver("GLOP")
    U = [(s.NumVar(-tr, tr, ""), s.NumVar(-tr, tr, "")) for _ in range(n)]
    D = s.NumVar(0, 1e6, "")
    d = np.sqrt(((X[:, None] - X[None]) ** 2).sum(-1))
    dm = d.max()
    for i in range(n):
        for j in range(i):
            near = d[i, j] < 1 + 3 * tr
            far = d[i, j] > dm - 6 * tr
            if not (near or far):
                continue
            e = (X[i] - X[j]) / d[i, j]
            dot = e[0] * (U[i][0] - U[j][0]) + e[1] * (U[i][1] - U[j][1])
            if near:
                s.Add(d[i, j] + dot >= 1)
            if far:
                s.Add(d[i, j] + dot <= D)
    s.Minimize(D)
    if s.Solve() != pywraplp.Solver.OPTIMAL:
        return None
    return X + np.array([[a.solution_value(), b.solution_value()] for a, b in U])


def ratio(X):
    d = np.sqrt(((X[:, None] - X[None]) ** 2).sum(-1))
    iu = np.triu_indices(len(X), 1)
    return d[iu].max() / d[iu].min(), d[iu].min()


def relax(X, best):
    r, m = ratio(X)
    X = X / m
    tr = 0.15
    for it in range(120):
        Y = lp_step(X, tr)
        if Y is None:
            tr /= 2
            if tr < 1e-10:
                break
            continue
        r2, m2 = ratio(Y)
        if r2 < r - 1e-13:
            if r - r2 < 0.05 * tr:
                tr /= 2
            X, r = Y / m2, r2
        else:
            tr /= 4
        if it == 25 and r > best + 0.08:
            break
        if tr < 1e-11:
            break
    return X, r


def rattlers(X, tol=1e-6):
    """points that are individually free: no direction-spanning active set"""
    n = len(X)
    d = np.sqrt(((X[:, None] - X[None]) ** 2).sum(-1))
    D = d.max()
    out = []
    for i in range(n):
        a = []
        for j in range(n):
            if j == i:
                continue
            e = (X[i] - X[j]) / d[i, j]
            if d[i, j] < 1 + tol:
                a.append(np.arctan2(e[1], e[0]))
            if d[i, j] > D - tol:
                a.append(np.arctan2(-e[1], -e[0]))
        a = np.sort(np.array(a))
        if len(a) < 2:
            out.append(i)
            continue
        gap = np.diff(np.append(a, a[0] + 2 * np.pi)).max()
        if gap > np.pi + 1e-4:   # active normals in an open half-plane: free
            out.append(i)
    return out


def start(n, rng):
    c = rng.random(2)
    g = np.array([[i + j / 2, j * np.sqrt(3) / 2] for i in range(-14, 15) for j in range(-14, 15)])
    g = g - np.array([c[0] + c[1] / 2, c[1] * np.sqrt(3) / 2])
    idx = np.argsort((g ** 2).sum(1) + rng.random(len(g)) * rng.choice([0, 1, 3]))
    X = g[idx[:n]]
    return X + rng.normal(0, rng.choice([0.02, 0.1, 0.25]), X.shape)


if __name__ == "__main__":
    a, b, sec, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rng = np.random.default_rng(seed)
    for n in range(a, b + 1):
        t = time.time()
        best, B, vals = 1e9, None, []
        while time.time() - t < sec:
            X, r = relax(start(n, rng), best)
            vals.append(r)
            if r < best:
                best, B = r, X
        vals = np.sort(vals)
        print(n, "D=%.8f" % best, "runs", len(vals), "hits", int((vals < best + 1e-7).sum()),
              "next", np.round(vals[vals > best + 1e-7][:2] - best, 6), "rattlers", len(rattlers(B)), flush=True)
