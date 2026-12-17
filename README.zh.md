<div align="center">

# Qatlib · 量子测量与推断

[English](README.md) · [论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumMeasurement) · [论文勘误](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumMeasurement&tab=errata) · [依赖与编译](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build) · [Apache-2.0](LICENSE)

</div>

> [!WARNING]
> **快速迭代中，尚不稳定。** 通过本地验证和逐条评审的成果会直接进入 `main`，此时整仓检查可能仍在运行。模块路径、定理陈述和证明范围都可能变化。需要复现时，请固定到已验证的提交。

本库研究如何利用测量结果推断未知量子态，涵盖量子态层析、态区分、量子假设检验与量子精密测量。

[论文索引](metadata/papers.json)将原文版次、Lean 声明和证明范围关联起来。复用结论前，请核对定理的前提与尚未覆盖的情形。

## 使用本库

安装 [elan](https://github.com/leanprover/elan) 后，获取本仓并进入仓库根目录。

```sh
git clone https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement.git
cd QatlibQuantumMeasurement
```

[工具链](lean-toolchain)固定为 Lean 4.35.0，唯一直接的 [Lake 依赖](lakefile.toml)是 [Qatlib v2026.12.11](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.11)。无需下载其他领域仓。

对示例中的量子态，选取两种测量相位得到的 Born 概率分别为 2/3 和 7/12。

```lean
import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher

#check QatlibQuantumMeasurement.Papers.AdaptiveDim20.pair_born_quadratures
```

[定理源码](QatlibQuantumMeasurement/Papers/AdaptiveDim20/PairFisher.lean)

只构建此模块时，先查看依赖，再获取所需缓存，最后运行 Lake。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
python3 -B scripts/check.py cache --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
lake build +QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

## 论文与勘误

本库只选有原创理论结果的研究论文，至少要有一条能精确陈述、可用证明或反例检验的命题。纯实验、纯数值报告若没有这类命题，直接跳过。综述、调查文章、教程、讲义和教材仅用于追溯原始出处。

**核查论文自身的理论错误是本库的核心任务。** 我们检查假设、推导和边界情形。发现命题不成立时，在论文的 `errata` 中记录原文位置、受影响的主张、反例或推导，以及已核实的修正。证明有缺口本身不足以判定命题为假。

合入前逐条评定主张（Claim）并给出整篇评价，目标是 A（完整覆盖）。B、C 需写明部分成果及其边界。D 表示尚未证明，不能算作证明交付。反例与修正定理单独记录。

每篇[论文记录](metadata/papers)的 `errata` 字段保留核查结论，区分已确认、仅记录和核查无误。发现疑点时，请[提交问题](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/new)，注明原文版次、页码或公式编号，并附上依据。

### 获取原文

使用 Python 3.11 或更高版本，先列出[原文清单](workflow/c01-wave13-paper-sources.json)中默认选取的条目，再下载对应版次。下载程序会核对每个文件的 SHA-256 摘要。

```sh
python3 -m venv ../QatlibQuantumMeasurement-paper-tools
. ../QatlibQuantumMeasurement-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumMeasurement-papers
```

### 第 10 批 C01 原文

[第 10 批原文清单](workflow/c01-batch10-w08-05-paper-sources.json)固定 W08.05 八篇论文的版次和阅读范围。在同一 Python 环境中列单并校验下载：

```sh
python -B scripts/fetch_papers.py --batch batch10-w08-05 --list
python -B scripts/fetch_papers.py --batch batch10-w08-05 --download ../QatlibQuantumMeasurement-papers
```

### 第 11 批 C01 原文

[第 11 批原文清单](workflow/c01-batch11-continuous-01-paper-sources.json)固定 `1302.4459v1` 及其割线秩、球性和例外态阅读目标。在同一 Python 环境中列单并校验下载：

```sh
python -B scripts/fetch_papers.py --batch batch11-continuous-01 --list
python -B scripts/fetch_papers.py --batch batch11-continuous-01 --download ../QatlibQuantumMeasurement-papers
```

### 量子精密测量的原文

[Bures 度量](metadata/papers/BuresRank16.json)的示例讨论对角单量子比特态族在秩变化处的行为。[保真度易感性](metadata/papers/FidSuscQFI14.json)的记录包含三个反例。两份记录分别说明适用条件和证明边界。

可在上面的 Python 环境中查看[原文清单](workflow/c06-transfer-paper-sources.json)和[版次核验记录](workflow/source-reviews/C06-transfer.json)，再运行以下命令获取这两篇论文。

```sh
python -B scripts/fetch_c06.py --list
python -B scripts/fetch_c06.py --download ../QatlibQuantumMeasurement-papers
```

## 版本与论文页

[论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumMeasurement)按本仓最新的 [`vYYYY.M.N` 标签](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tags)索引论文、定理和勘误。序号 `N` 在各仓每月独立递增。复用时固定标签或提交，`main` 可能已有后续改动。

论文专属定理位于 `QatlibQuantumMeasurement/Papers/<PaperId>/`。跨论文共享的数学接口按需放入 `Concepts/` 或 `Foundations/`。每篇论文的 [Metadata v4 记录](metadata/papers)关联原始主张、Lean 声明和勘误。维护流程见[本仓技能](.agents/skills/qatlib-paper-library/SKILL.md)。

迁入的论文模块尽量保留原有声明名。导入时使用本仓模块路径，查询时以论文页给出的完整定理名为准，部分名称仍以 `Qatlib.Papers.` 开头。

## 验证

[版本记录](workflow/baseline.json)将 [Qatlib v2026.12.11](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.11) 与 [Metadata v2026.12.11](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.11) 配对。[Lake 清单](lake-manifest.json)锁定间接依赖。

`main` 按变更路径运行两条独立流程，也可手动触发。[Metadata 校验](.github/workflows/verify.yml)按固定版 schema 检查记录、索引和网页数据。只改 Metadata 无需编译。[Lean 验证](.github/workflows/lean.yml)编译定理库，再复用构建产物审计传递公理。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。

在工具链和依赖锁不变时，主线可复用上次成功构建的本库产物。Lake 检查依赖并重建过期模块。如需独立复验，可手动触发 Lean 工作流，从固定的上游缓存重新构建本库。

在含 `jsonschema>=4.18,<5` 的 Python 3.11 或更高版本环境中，将 `METADATA_CHECKOUT` 指向上述固定版 Metadata 仓的本地检出，按需运行对应的检查。

```sh
python3 -B scripts/check_metadata.py --reference "$METADATA_CHECKOUT"
```

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)
