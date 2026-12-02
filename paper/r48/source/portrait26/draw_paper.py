"""Draw the manuscript portrait from the certified degree-26 orbit meshes."""

import csv
import gzip
import json
from fractions import Fraction
from itertools import groupby
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 6.5, 4.92
INK = "0.10"


def read_legs():
    curves = {}
    with gzip.open(HERE / "orbit_legs.csv.gz", "rt", newline="") as stream:
        rows = csv.DictReader(stream)
        for (number, side), half in groupby(rows, lambda row: (int(row["cycle"]), int(row["side"]))):
            r, outward, inward = np.array(
                [(float(row["r"]), float(row["y_out"]), float(row["y_in"])) for row in half]
            ).T
            curves[number, side] = side * r, outward, inward
    return curves


def leg(ax, x, y, width=1.0):
    """Crop in x with one guard vertex and omit only exactly collinear horizontal vertices."""
    lo, hi = ax.get_xlim()
    keep = (lo <= x) & (x <= hi)
    inside = np.flatnonzero(keep)
    if len(inside) == 0:
        return
    start, end = max(0, inside[0] - 1), min(len(x), inside[-1] + 2)
    x, y = x[start:end], y[start:end]
    vertices = np.ones(len(x), dtype=bool)
    vertices[1:-1] = (y[:-2] != y[1:-1]) | (y[1:-1] != y[2:])
    ax.plot(x[vertices], y[vertices], color=INK, lw=width, solid_joinstyle="round",
            solid_capstyle="round", zorder=3)


def panel(figure, position, title, xlim, ylim, xlabel, ylabel):
    x, y, width, height = position
    ax = figure.add_axes([x / WIDTH, y / HEIGHT, width / WIDTH, height / HEIGHT])
    ax.set(xlim=xlim, ylim=ylim, xlabel=xlabel, ylabel=ylabel)
    ax.set_title(title, loc="left", fontweight="bold", fontsize=9, pad=5)
    ax.tick_params(length=2.8, width=0.65, pad=2)
    ax.spines[["left", "bottom"]].set_linewidth(0.65)
    return ax


def arrow(ax, start, end):
    ax.annotate("", xy=end, xytext=start, zorder=5,
                arrowprops=dict(arrowstyle="-|>", color=INK, lw=0.85, mutation_scale=9,
                                shrinkA=0, shrinkB=0))


def physical_profile(x, certificate):
    def polynomial(key):
        return sum(float(Fraction(a)) * x**int(power)
                   for power, a in certificate["field"][key].items())
    n = certificate["N"]
    return (polynomial("even") + float(certificate["B"][0]) * polynomial("odd_shape") / n
            - float(certificate["alpha"][0]) * (x / n)**7)


def draw():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
        "font.size": 8, "axes.labelsize": 8.5, "axes.labelpad": 1.0,
        "axes.spines.right": False, "axes.spines.top": False,
        "pdf.fonttype": 42, "pdf.compression": 9, "path.simplify": False,
        "savefig.facecolor": "white",
    })
    cert = json.loads((HERE / "certificate.json").read_text())
    curves = read_legs()
    heights = [float(c["h"][0]) for c in cert["cycles"]]
    n = cert["N"]
    fig = plt.figure(figsize=(WIDTH, HEIGHT))

    overview = panel(fig, (.65, 2.02, 2.50, 2.55), "(a) Six upper crossings",
                     (-1.82, 1.82), (-1.05, 23.4), r"$x$", r"$y$ (arsinh scale)")
    def compress(y):
        return np.arcsinh(1000 * y)
    yticks = np.array([0, .01, 1, 100, 10000, 1000000])
    overview.set_yticks(compress(yticks), ["0", "0.01", "1", r"$10^2$", r"$10^4$", r"$10^6$"])
    overview.set_xticks([-1.5, -1, 0, 1, 1.5], ["−1.5", "−1", "0", "1", "1.5"])
    overview.grid(axis="y", color=".88", lw=.55)
    overview.axvline(0, color=".60", lw=.65, ls=(0, (2, 3)))
    for i in range(6, 0, -1):
        for side in (1, -1):
            x, upper, lower = curves[i, side]
            leg(overview, x, compress(upper))
            leg(overview, x, compress(lower))
        overview.plot(0, compress(heights[i-1]), "o", ms=3.5, mfc="white",
                      mec=INK, mew=.8, zorder=4)
    for i in (1, 4, 5, 6):
        overview.annotate(str(i), (-.4, compress(heights[i-1])), xytext=(0, 2.4),
                          textcoords="offset points", ha="center", fontweight="bold")
    overview.annotate("2, 3", (0, compress(heights[1])), xytext=(.45, 4.04),
                      ha="center", va="center", fontweight="bold",
                      arrowprops=dict(arrowstyle="-", color=".35", lw=.65, shrinkB=3))
    x, upper, _ = curves[6, 1]
    coords = [(r, compress(np.interp(r, x[::-1], upper[::-1]))) for r in (.33, .67)]
    arrow(overview, *coords)

    turns = panel(fig, (3.96, 3.69, 2.43, .88), "(b) First three right turns",
                  (.48, .77), (-.0013, .0151), r"$x$", r"$y$")
    turns.yaxis.labelpad = 6
    turns.set_xticks([.5, .6, .7], ["0.5", "0.6", "0.7"])
    turns.set_yticks([0, .006, .012], ["0", "0.006", "0.012"])
    for i in (3, 2, 1):
        x, upper, lower = curves[i, 1]
        leg(turns, x, upper)
        leg(turns, x, lower)
        turns.plot(x[0], upper[0], "o", color=INK, ms=2.8, zorder=4)
    for i, ordinate in ((1,.0017), (3,.0132)):
        turns.text(.501, ordinate, str(i), size=8, weight="bold")

    turns.annotate("2", (.547, heights[1]), xytext=(.505, .0090), weight="bold",
                   va="center", arrowprops=dict(arrowstyle="-", lw=.6, color=INK))

    valley = panel(fig, (3.96, 2.02, 2.43, .94), "(c) Fourth cycle at the valley",
                   (.712, 1.063), (-.004, .093), r"$x$", r"$y$")
    valley.yaxis.labelpad = 6
    valley.set_xticks([.75, .85, .95, 1.03], ["0.75", "0.85", "0.95", "1.03"])
    valley.set_yticks([0, .04, .08], ["0", "0.04", "0.08"])
    grid = np.linspace(.712, 1.063, 1400)
    valley.plot(grid, physical_profile(grid, cert), color=".35", ls=(0, (3, 2.3)),
                lw=1.0, zorder=2)
    x, upper, lower = curves[4, 1]
    leg(valley, x, upper)
    leg(valley, x, lower)
    outward_x = (.890, .957)
    arrow(valley, *((r, np.interp(r, x[::-1], upper[::-1])) for r in outward_x))
    inward_x = (.920, .864)
    arrow(valley, *((r, np.interp(r, x[::-1], lower[::-1])) for r in inward_x))
    valley.plot(x[0], upper[0], "o", color=INK, ms=2.8, zorder=4)
    valley.annotate(r"$P(x)$", (.848, physical_profile(.848, cert)), xytext=(.782, .052),
                    ha="center", arrowprops=dict(arrowstyle="-", color=".30", lw=.65))

    valley.text(.745, heights[3]+.002, "4", weight="bold", va="bottom")
    floor_x = float(cert["geometry"][0]["valley_radius"][0])
    valley.annotate("floor", (floor_x, physical_profile(floor_x, cert)),
                    xytext=(.953, .037), ha="right", fontsize=8,
                    arrowprops=dict(arrowstyle="-", color=INK, lw=.65))

    seed = panel(fig, (.65, .44, 2.50, .94), "(d) Lower hits in seed coordinates",
                 (-1.74, 1.16), (-3.15, .68), r"$Nx$", r"$N^{14}y$")
    seed.set_xticks([-1, 0, 1])
    seed.set_yticks([-2.65, 0], ["−2.65", "0"])
    seed.axvline(0, color=".63", lw=.65, ls=(0, (2, 3)))
    seed.axhline(0, color=".82", lw=.55)
    for i in range(6, 0, -1):
        for side in (1, -1):
            x, _, lower = curves[i, side]
            leg(seed, n * x, float(n**14) * lower)
            seed.plot(0, float(n**14) * lower[-1], "o", ms=4.3, mec=INK, mfc="white", mew=.85, zorder=4)
    seed.plot(0, 0, "+", ms=5.3, mew=1.0, color=INK, zorder=4)
    x, _, lower = curves[1, -1]
    arrow(seed, *((u, np.interp(u, n*x, float(n**14)*lower)) for u in (-.16, -.58)))

    turn = panel(fig, (3.96, .44, 2.43, .94), "(e) First right turn in local units",
                 (-8, .62), (-5.3, 3.0), r"$\xi$", r"$\eta$")
    turn.set_xticks([-8, -4, 0])
    turn.set_yticks([-4, 0, 2])
    turn.axvline(0, color=".74", lw=.55)
    turn.axhline(0, color=".74", lw=.55)
    chart = np.genfromtxt(HERE / "turn_chart.csv", delimiter=",", names=True)
    turn.plot(chart["xi"], chart["eta"], color=INK, lw=1.05)
    turn.plot(0, 0, "o", ms=3.0, color=INK)
    for a, b in ((-1.84, -1.57), (3.05, 3.83)):
        endpoints = [np.interp([a, b], chart["tau"], chart[key]) for key in ("xi", "eta")]
        arrow(turn, *zip(*endpoints))

    fig.savefig(HERE / "six_cycles_print.pdf",
                metadata={"Title": "Six ordinary valley cycles for a degree-26 primitive",
                          "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    draw()
