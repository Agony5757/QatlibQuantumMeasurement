# 量子测量与推断

[English](README.md) · [规划 #1](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/1) · [台账 #15](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/15) · [Apache-2.0](LICENSE)

本仓研究量子态层析、态区分、假设检验与量子计量。 [论文索引](metadata/papers.json)有 317 条登记。部分论文只覆盖选定结论，范围与缺口见各篇记录。

万篇计划中本仓负责 718 篇，[C01 历史筛选清册](workflow/c01-frozen-roster.json)保留其原有范围。C09 由[量子动力学仓](https://github.com/quantum-atlas-ai/QatlibQuantumDynamics/issues/1)第 118–130 批负责。旧综述提到的[调组作品](workflow/assigned-elsewhere.csv)不在本仓另开批次。 执行 `python3 -B scripts/check_assignment.py` 可核对跨仓重复项。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 Qatlib v2026.12.10 和 Metadata v2026.12.10，数据格式为 v4。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
python3 -B scripts/check.py cache --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
lake build +QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

```lean
import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

[消费者示例](verification/AdaptiveHighDimConsumer.lean) · 在 AdaptiveDim20 的测试态上，两次指定的 Born 概率分别为 2/3 和 7/12。

## 固定版论文

[原文清单](workflow/c01-batch9-confidence-01-paper-sources.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。 可用 `--wave 23` 替代下列批次选择。

```sh
python3 -m venv ../QatlibQuantumMeasurement-paper-tools
. ../QatlibQuantumMeasurement-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list --batch batch9-confidence-01
python -B scripts/fetch_papers.py --download ../QatlibQuantumMeasurement-papers --batch batch9-confidence-01
```

[C06 量子计量清单](workflow/c06-transfer-paper-sources.json)固定两篇原文版次，独立于 C01 准入名单。[BuresRank16](metadata/papers/BuresRank16.json)处理对角量子比特态在秩变化处的特例，[FidSuscQFI14](metadata/papers/FidSuscQFI14.json)保留三个反例。两篇记录均列出证明范围和缺口。沿用上方固定的 Python 环境。

```sh
python -B scripts/fetch_c06.py --list
python -B scripts/fetch_c06.py --download ../QatlibQuantumMeasurement-papers
```

综述、教材等二手来源只作背景。独立证明任务应追溯至原始研究，固定原文版次并标注具体主张。[C06 来源审查](workflow/source-reviews/C06-transfer.json)记录了这两篇的核验依据。

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AdaptiveHighDimConsumer.lean
```

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
