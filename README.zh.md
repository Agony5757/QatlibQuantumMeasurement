<div align="center">

# Qatlib · 量子测量与推断

[English](README.md) · [论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumMeasurement) · [论文勘误](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumMeasurement&tab=errata) · [依赖与编译](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build) · [Apache-2.0](LICENSE)

</div>

本库研究如何利用测量结果推断未知量子态，涵盖量子态层析、态区分和量子假设检验。

[论文索引](metadata/papers.json)将原文版次、Lean 声明和证明范围关联起来。复用结论前，请核对定理的前提与尚未覆盖的情形。

## 使用本库

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录执行命令。[工具链](lean-toolchain)固定为 Lean 4.35.0，唯一直接的 [Lake 依赖](lakefile.toml)是 [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10)。无需下载其他领域仓。

对示例中的量子态，选取两种测量相位得到的 Born 概率分别为 2/3 和 7/12。

```lean
import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher

#check QatlibQuantumMeasurement.Papers.AdaptiveDim20.pair_born_quadratures
```

[定理源码](QatlibQuantumMeasurement/Papers/AdaptiveDim20/PairFisher.lean) · [调用示例](verification/AdaptiveHighDimConsumer.lean)

只构建此模块时，先查看依赖，再获取所需缓存，最后运行 Lake。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
python3 -B scripts/check.py cache --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
lake build +QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

## 论文与勘误

本库只对原始研究论文中的结果开展形式化。综述、调查文章、教程、讲义和教材用于了解背景、追溯原始出处。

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

## 验证

[版本记录](workflow/baseline.json)将 [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) 与 [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10) 配对。[Lake 清单](lake-manifest.json)锁定间接依赖。全部检查见[验证工作流](.github/workflows/verify.yml)。

如需验证整个库，依次运行静态检查、构建、公理审计和上面的调用示例。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AdaptiveHighDimConsumer.lean
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)
