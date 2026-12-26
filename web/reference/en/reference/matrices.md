# Labeled matrices and PCA

Suppose the columns of a table hold readings from different rooms. A second table lists the room names in a different order.
Use `std::bioc` to match the labels by ID before comparing readings. To work with a mix of numeric and text columns in one table, see [Data frames](./dataframes.md).

## Attach labels by ID with `annotate_samples`

Give `summarized` the row IDs, the column IDs and the numeric rows, in that order.
Here each row is a feature and each column is a sample. The matrix at index 0 contains the measurements.

```yulang
use std::bioc::*

my log = summarized ["level","echo"] ["01","1","3"] [[60,72,64],[7,9,5]]
my rooms = [["key","room"],["3","Hall"],["1","Studio"],["01","Hall"]]
my joined = log.annotate_samples rooms
say joined.sample_annotations
say: joined.assay_at 0
```

```text
[[id, room], [01, Hall], [1, Studio], [3, Hall]]
[[60.0, 72.0, 64.0], [7.0, 9.0, 5.0]]
```

The first row of `rooms` holds the headers. The first column contains string IDs, so `"01"` and `"1"` are distinct.
The result keeps the original order of the measurements. Only the new labels move.

Use `annotate_features` to attach units or other labels to the rows.
On either axis, the two sets of IDs must match exactly. A missing, extra or repeated ID causes an error.
To replace an annotation table instead of adding new columns, use `with_row_data` or `with_col_data`.
See [annotation tables](https://github.com/momota1029/yulang/blob/main/examples/bioc/annotations.md) for examples with more than one matrix.

## Group columns and choose their order with `subset_ids`

Column 0 of the annotation table holds the IDs. Group by column 1, the room name, and select the two Hall readings in reverse order.

```yulang
use std::bioc::*

my log = summarized ["level","echo"] ["01","1","3"] [[60,72,64],[7,9,5]]
my rooms = [["key","room"],["3","Hall"],["1","Studio"],["01","Hall"]]
my joined = log.annotate_samples rooms
my groups = joined.sample_groups_at 1
say groups.levels
say groups.indices
my chosen = joined.subset_ids ["echo"] ["3","01"]
say chosen.sample_annotations
say: chosen.assay_at 0
```

```text
[Hall, Studio]
[[0, 2], [1]]
[[id, room], [3, Hall], [01, Hall]]
[[5.0, 7.0]]
```

`levels` lists the groups in order of first appearance. The lists in `indices` contain the original zero-based column positions.
`subset_ids` takes row IDs first and column IDs second. The labels and measurements stay together.
To reorder a whole axis, use `align_features` or `align_samples`. To keep only some IDs on one axis, use `select_feature_ids` or `select_sample_ids`.

## Store the nonzero entries with `sparse_matrix`

In a matrix of event counts, each row represents a counter and each column a time window.
Pass the dimensions, row positions, column positions and values as separate arguments.
The two records for position `(2, 0)` add up to 3.

```yulang
use std::bioc::sparse::*

my m = sparse_matrix 3 2 [0,2,2,1] [0,0,0,1] [3.0,1.0,2.0,6.0]
say m.nnzero
say m.col_ptr
say m.row_sums
say m.col_means
say: m.block [2,1] [1,0]
```

```text
3
[0, 2, 3]
[3.0, 6.0, 3.0]
[2.0, 2.0]
[[0.0, 3.0], [6.0, 0.0]]
```

`nnzero` counts the three nonzero entries after merging. In the compressed storage, `col_ptr` gives the start of each column and one final end position.
The first column occupies positions 0 and 1. The second occupies position 2.
An omitted cell counts as zero, including in the denominator of `col_means`. For missing observations, use a separate mask.

## Add sparse matrices and read a rectangle with `block`

Apply two corrections. The first cancels the count at `(0, 0)`, and the second adds 4 at `(2, 1)`.

```yulang
use std::bioc::sparse::*

my m = sparse_matrix 3 2 [0,2,2,1] [0,0,0,1] [3.0,1.0,2.0,6.0]
my d = sparse_matrix 3 2 [0,2] [0,1] [-3.0,4.0]
my sum = sparse_add m d
say sum.nnzero
say: sum.block [2,0,2] [1,0]
```

```text
3
[[4.0, 3.0], [0.0, 0.0], [4.0, 3.0]]
```

The sum still has three nonzero entries. `block` returns a dense rectangle with the requested rows and columns, including repeated positions.
The row order `[2,0,2]` puts the same counter at both ends, and `[1,0]` reverses the windows.
Use `realize` only when the entire dense matrix will fit in memory.
See [sparse storage and operations](https://github.com/momota1029/yulang/blob/main/examples/bioc/sparse.md) for the compressed column constructor and matrix products.

## Compare principal components with `loading_profile`

Principal component analysis (PCA) expresses variation in the measurements along new axes.
A loading is the signed weight of one feature on an axis.
Use `assay_pca` to fit two components and `loading_profile` to select the same two features for both.

```yulang
use std::bioc::*
use std::bioc::pcatools::*

my data = summarized ["level","echo","noise"] ["a","b","c","d"]
    [[-1,1,0,0],[0,0,-2,2],[1,-1,0,0]]
my fit = assay_pca(rank=just 2,0,data)
my table = fit.loading_profile [0,1] 2
say table.components
say table.features
say table.contributions
say table.covered
```

```text
[PC1, PC2]
[echo, level]
[[100.0, 0.0], [0.0, 50.0]]
[100.0, 50.0]
```

The component indices `[0,1]` select PC1 and PC2. The final `2` limits the table to two features, ranked by the sum of their squared loadings across the selected components.
Here `level` and `noise` tie. The earlier row, `level`, comes first.

For each component, `contributions` divides each squared loading by the sum over **all features retained in the fit** and reports a percentage.
`covered` adds the displayed rows. They account for 100% of the squared loadings of PC1 and 50% of those of PC2.
The separate field `percent` reports how much of the total variance each component explains.

## Draw the scores and loadings in Yumark

Import `std::mark::pcatools::*` to put figures in a [Yumark document](./documents.md).
Start with [the room acoustics tutorial](./first-chart.md) or open the [full two-page report source](https://github.com/momota1029/yulang/blob/main/examples/yumark_statistics/pcatools_profile.yu).

| Expression in the full report | How to read the figure |
| --- | --- |
| `fit.biplot_layer edge 1 (just 2) 0 1 0` | Plot PC1 against PC2. Column 1 determines the color and group outline. Column 2 determines the marker shape. The last 0 hides loading arrows. |
| `geom_encircle(s_shape=0.65, expand=0.032)` | Draw an outline to guide the eye around a group of points. It carries no confidence level. |
| `fit.loading_map [0,1,2] 5` | Compare the signs and sizes of the loadings of five features on three axes. |
| `fit.contribution_plot [0,1,2] 5` | Compare squared loadings for the same features. The pale segment accounts for the remaining features. |
