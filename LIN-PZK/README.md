# Theorem 9.1 和 Theorem 10.1 的栈机证明

从 [StackComplete.lean](StackComplete.lean) 开始。该文件给出两个无条件定理，并证明同一个可靠性常数适用于两项结论。

```lean
import StackComplete

#check PZK.theorem_10_1
#check LIN91.theorem_9_1
#check Strict.simultaneous
#print axioms Fast.stackTarget
#print axioms PZK.theorem_10_1
#print axioms LIN91.theorem_9_1
```

| 声明 | 核对内容 |
| --- | --- |
| `PZK.theorem_10_1 : PZK.Theorem10_1` | 直接证明原 [Statement.lean](Statement.lean) 中的命题，得到 `PZK.PZKLog s = PZK.RE` 及每种 RE 语言的 `PZK.Precise s L` |
| `LIN91.theorem_9_1 : LIN91.Theorem9_1` | 使用 [Theorem9_1.lean](Theorem9_1.lean) 中的标准模型，得到 `LIN4Log`、`LIN4`、`LIN` 分别等于 RE，以及逐语言的精确界 |
| `Strict.complete` | 上述两个命题的合取 |
| `Strict.simultaneous` | 存在同一个实数 `0 < s < 1`，同时满足四项类等式与两项逐语言结论 |
| `Strict.uniform` | 对每组合法参数和任意程序代码，源游戏的七项字段均满足原 `PZK.Uniform` |
| `Fast.stackTarget` | 直接给出原 [StackBridge.lean](StackBridge.lean) 所需的 `Fast.StackTarget` |

## 与文稿结论的对应

文稿中两条定理都先选常数，再量化语言。Lean 的 `Strict.simultaneous` 选取同一常数，先证明第 10.1 条，再通过 `LIN91.forget_simulation` 保留同一验证器和策略得到第 9.1 条所需的性质。

| 文稿要求 | 对应定义或证明 |
| --- | --- |
| 两证明者、一轮，抽行后均匀选择行内位置 | [LinearTest/Game.lean](LinearTest/Game.lean) 的游戏和得分，及 [Protocol.lean](Protocol.lean) 的 `Verifier`、`Fair`、`OneFour` |
| 每行有一个或四个位置，Alice 回答至多四位，Bob 回答一位 | `PZK.OneFour` 和 `LinearTest.Game.Answer`，Bob 的回答类型为 `Bool` |
| 成员有达到满分的有限维策略，非成员的纠缠值上界为 s | `PZK.Recognizes` 与 `LIN91.Wins` |
| 每个成员有一个满分策略，固定的经典模拟器在所有问题对上精确模拟该策略 | `PZK.Precise` 在语言层给出模拟器，`PZK.Recognizes` 在每个成员处给出策略，`Exact` 比较全部问题对上的分布 |
| 长度 n ≥ 2 时两个问题长度及随机带长度均至多为 log₂ n − log₂ log₂ n + Oₗ(1) | 两个 `Precise` 中对每个输入字的上界，`V.questions` 取两个问题长度的最大值，`tape + 2` 计入抽取行内位置的两位 |
| 正概率行数及其中出现的变量数均为 Oₗ(n / log n) | `PZK.Full` 保证每行能被抽中且每个变量均出现，两个 `Precise` 中用 `PZK.scale` 对两种基数给出上界 |

## 五台机器如何接入原定理

[StrictMachines.lean](StrictMachines.lean) 为 [CountAccess.lean](CountAccess.lean) 中的五项接口分别构造满足 `LinearTest.PolyStack.Computes` 的程序。原始输入、计时和输出规则见 [Advance/StackMachine.lean](Advance/StackMachine.lean)。

| 接口 | 输出约定 | 正确性范围 |
| --- | --- | --- |
| tape | 输出长度为随机带长度 | 所有输入字 |
| draw | 按 `stackNumber` 解码为抽中行号 | 所有输入字和任意自然数随机输入 |
| arity | 输出长度为行宽 | 每个合法行号 |
| port | 按 `stackNumber` 解码为变量编号 | 每个合法行号和行内位置 |
| rhs | 输出长度等于 1 当且仅当右端为真 | 每个合法行号 |

[StrictAccess.lean](StrictAccess.lean) 证明低位截取保留抽样所用的每一位。行号及端口读取对越界输入按相应的非零基数取模，并证明合法编号保持不变。原计数程序由带长计算行数和变量数，得到全部七项字段。随后使用原 [TapeOnly.lean](TapeOnly.lean) 的短随机带归约，得到 [Statement.lean](Statement.lean) 所要求的验证器、时钟、模拟器和数值界。

## 可计算性依据

1. [Words.lean](Words.lean) 用二进制字定义扫描、分支和有界循环。每个循环同时受迭代次数与累加器长度约束。
2. [Realize.lean](Realize.lean) 证明这些操作可在有限栈组上执行。[PhysicalBank.lean](PhysicalBank.lean) 处理计时预算和辅助输入的低位前缀。[StackMachineCompiler.lean](StackMachineCompiler.lean) 将有限控制、栈位和输出映射到原机器。
3. [StrictCore.lean](StrictCore.lean)、[StrictLoop.lean](StrictLoop.lean) 和 [StrictBound.lean](StrictBound.lean) 把类型化数据编码为字，证明算术、列表、表格、前缀递推、求和和有界搜索的实现。专用输入编码见 [StrictInput.lean](StrictInput.lean)。
4. [StrictDeck.lean](StrictDeck.lean)、[StrictMask.lean](StrictMask.lean)、[StrictConvert.lean](StrictConvert.lean) 和 [StrictRaw.lean](StrictRaw.lean) 实现抽样、重采样和列转换。[StrictPublic.lean](StrictPublic.lean) 证明源游戏的字段计算。
5. 该证明针对实际使用的操作及游戏族。它没有假定任意旧版 `Fast.PT` 推导都可编译。旧的混合模型结果保留在 [Complete.lean](Complete.lean) 中。新增栈机证明沿用原始命题与计算模型。

## 复核

工程锁定 Lean 4.19.0。标准逐模块检查可在根目录运行 `bash verify.sh`，已有依赖缓存时可加 `--use-existing-cache`。脚本构建库并调用 [CheckStack.lean](CheckStack.lean)、[ReplayStack.lean](ReplayStack.lean) 和 [StackPaths.lean](StackPaths.lean)。

本次按依赖分组执行 Lean 检查、传递公理检查和独立内核重放。共核对 27,132 个本地逻辑声明和 36 条指定依赖路径。复现入口为 `bash audit-stack/rerun.sh`。详细方法和限制见 [复核说明](audit-stack/README.md)。原始 1,419 个 Lean 文件逐字节保留，原版说明见 [README-original.md](README-original.md)。

Lean 核对的是这些定义下的证明。使用者仍可按论文逐条审查计算模型、量词和通信量定义。这里的机器存在性是数学证明，未提取可直接运行的高效验证器。
