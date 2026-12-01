"""Run e18_ilp over a grid in parallel; appends to e18_ilp.tsv."""
import os, sys, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e18_ilp as E
GRID = ([(3, 4, s, c) for s in (12, 14, 16, 18, 20) for c in (1, 2)] +
        [(3, 5, s, 1) for s in (27, 33, 39, 45)] + [(3, 5, s, 2) for s in (27, 39)] +
        [(5, 3, s, c) for s in (10, 15, 20, 25) for c in (1, 2)] +
        [(7, 2, s, 1) for s in (6, 8, 10, 12)] + [(5, 4, s, 1) for s in (40, 60, 80)])
def go(g):
    try:
        return E.run(*g, tl=1500)
    except Exception as e:
        return dict(p=g[0], n=g[1], s=g[2], codim=g[3], status="ERR " + repr(e)[:60])
if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e18_ilp.tsv")
    with open(path, "a") as fh, mp.Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 8) as pool:
        for d in pool.imap_unordered(go, GRID):
            fh.write("\t".join(f"{k}={v:.3f}" if isinstance(v, float) else f"{k}={v}" for k, v in d.items()) + "\n"); fh.flush()
