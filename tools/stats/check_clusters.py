"""Compare distances, partitions and full linkage histories."""

import numpy as np
from scipy.cluster.hierarchy import cophenet, cut_tree, linkage
from scipy.spatial.distance import cdist, pdist, squareform


def distances(suite):
    rng = np.random.default_rng(76)
    x = rng.normal(size=(11, 5))
    y = rng.normal(size=(4, 5))
    x[::2, 1] = 0
    y[0, 1] = 0
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my cloud = x.with_metric manhattan
my ds = x.pairwise_distances
"""
    cases = [
        ("ds", squareform(pdist(x))),
        ("cloud.condensed_distances", pdist(x, "cityblock")),
        ("(precomputed ds).condensed_distances", pdist(x)),
        ("cloud.distance_matrix", squareform(pdist(x, "cityblock"))),
        ("cloud.distance 5 1", cdist(x[5:6], x[1:2], "cityblock")[0, 0]),
        ("jaccard_distance [false,true,true] [true,false,true]", 2 / 3),
    ]
    for name, metric in [
        ("euclidean", "euclidean"),
        ("manhattan", "cityblock"),
        ("chebyshev", "chebyshev"),
        ("cosine_distance", "cosine"),
        ("correlation_distance", "correlation"),
        ("canberra", "canberra"),
        ("hamming_distance", "hamming"),
    ]:
        cases.append((f"x.distances_to {name} y", cdist(x, y, metric)))
    suite.run(["::methods", "::distance"], setup, cases)
    suite.run(
        ["::distance"],
        "",
        [
            ("euclidean [3e-245,4e-245] [0,0]", 5e-245),
            ("euclidean [3e225,4e225] [0,0]", 5e225),
            ("cosine_distance [2e-245,0] [0,2e250]", 1.0),
            ("canberra [1e308,0] [-1e308,0]", 1.0),
        ],
        atol=0,
    )


def hierarchy(suite, with_r=False):
    rng = np.random.default_rng(72)
    for n, p in [(2, 1), (7, 4), (19, 3)]:
        x = rng.normal(size=(n, p))
        base = f"my x = {x.tolist()}\n"
        setup = base + "my space = x.pairwise_distances.precomputed\n"
        cases = []
        for name in ["single", "complete", "average", "weighted", "ward"]:
            setup += f'my t_{name} = x.hclust "{name}"\n'
            z = linkage(x, method=name)
            cases.extend(
                [
                    (f"t_{name}.linkage_matrix", z),
                    (f"x.hclust_{name}.linkage_matrix", z),
                    (f"space.linkage_{name}.linkage_matrix", z),
                    (f"t_{name}.cophenetic_distances", cophenet(z)),
                    (f"t_{name}.cut {n // 2}", cut_tree(z, n // 2).ravel()),
                    (f"t_{name}.cut 2", cut_tree(z, 2).ravel()),
                ]
            )
        suite.run(["::methods"], setup, cases)
        custom = base + 'my d = x.with_metric canberra\nmy h = d.linkage "average"\n'
        z = linkage(pdist(x, "canberra"), method="average")
        suite.run(
            ["::methods", "::distance"],
            custom,
            [
                ("h.linkage_matrix", z),
                ("h.cophenetic_distances", cophenet(z)),
                ("h.cut_height 2.75", cut_tree(z, height=2.75).ravel()),
            ],
        )
        if with_r:
            data = f"matrix(c({','.join(map(str, x.ravel()))}),ncol={p},byrow=TRUE)"
            h = f'hclust(dist({data}), method="ward.D2")'
            suite.run(
                ["::methods"],
                base + 'my t = x.hclust "ward"\n',
                [
                    ("t.heights", suite.r_values([h + "$height"])),
                    ("t.cut 2", suite.r_values([f"cutree({h},k=2)-1L"])),
                    ("t.cophenetic_distances", suite.r_values([f"as.numeric(cophenetic({h}))"])),
                ],
            )


def cluster_scores(suite):
    from sklearn import metrics
    from sklearn.cluster import DBSCAN

    rng = np.random.default_rng(2018)
    x = np.concatenate(
        [rng.normal(c, 0.55, size=(k, 2)) for k, c in [(9, -1), (7, 2), (5, 6), (1, 10)]]
    )
    y = [712] * 9 + [-15] * 7 + [6] * 5 + [0]
    other = [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3]
    setup = f"""
my x = {x.tolist()}
my labels = {y}
my cloud = x.with_metric manhattan
"""
    cases = [
        ("x.silhouette_samples labels", metrics.silhouette_samples(x, y)),
        ("x.silhouette_score labels", metrics.silhouette_score(x, y)),
        ("x.calinski_harabasz labels", metrics.calinski_harabasz_score(x, y)),
        ("x.davies_bouldin labels", metrics.davies_bouldin_score(x, y)),
        ("cloud.silhouettes labels", metrics.silhouette_samples(x, y, metric="manhattan")),
    ]
    for name, metric in [("x.dbscan", "euclidean"), ("cloud.density_clusters", "manhattan")]:
        for eps, k in [(0.35, 3), (1.2, 4), (0.1, 1), (3.5, 40)]:
            ident = f"d{len(cases)}"
            setup += f"my {ident} = {name} {eps} {k}\n"
            db = DBSCAN(eps=eps, min_samples=k, metric=metric).fit(x)
            core = np.zeros(len(x), dtype=int)
            core[db.core_sample_indices_] = 1
            cases.extend(
                [
                    (f"{ident}.labels", db.labels_),
                    (rf"{ident}.core.map (\v -> if v: 1 else: 0)", core),
                    (f"{ident}.noise", np.sum(db.labels_ < 0)),
                    (f"{ident}.clusters", len(set(db.labels_) - {-1})),
                ]
            )
    suite.run(["::methods", "::distance"], setup, cases)
    for reference, labels in [
        (y, other),
        (y, y),
        ([1] * 4, [0] * 4),
        ([1, 2, 3, 4], [1, 2, 3, 4]),
        ([1, 1, 1, 1], [6, 7, 8, 9]),
        (other, [-1] * len(other)),
    ]:
        setup = f"my scores = partition_scores {reference} {labels}\n"
        suite.run(
            ["::partitions"],
            setup,
            [
                (f"scores.{name}", fn(reference, labels))
                for name, fn in [
                    ("rand", metrics.rand_score),
                    ("adjusted_rand", metrics.adjusted_rand_score),
                    ("fowlkes_mallows", metrics.fowlkes_mallows_score),
                    ("mutual_info", metrics.mutual_info_score),
                    ("homogeneity", metrics.homogeneity_score),
                    ("completeness", metrics.completeness_score),
                    ("v_measure", metrics.v_measure_score),
                ]
            ],
        )
