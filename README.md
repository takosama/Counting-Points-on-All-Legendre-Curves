# Counting-Points-on-All-Legendre-Curves
全Legendre曲線の点数をΘ(p)ワード演算で求める決定的アルゴリズム
We present a deterministic algorithm for computing the numbers of rational points on all Legendre elliptic curves (E_\lambda: y^2=x(x-1)(x-\lambda)) over (\mathbb{F}_p), where (p) is an odd prime and (\lambda\in\mathbb{F}_p\setminus{0,1}), in worst-case (\Theta(p)) word operations and (O(p)) words of space.

The algorithm exploits imaginary quadratic ideal class group actions to construct multidimensional boxes of isogenous elliptic curves. Expensive point-counting operations using Schoof's algorithm are restricted to representative curves, while signed Frobenius traces are propagated through modular polynomial relations. A packing argument bounds the number of representatives, and a uniform distribution estimate for Frobenius traces modulo composite integers eliminates the remaining logarithmic overhead through an amortized analysis of the selected isogeny degrees.

The resulting complexity matches the natural lower bound imposed by explicit output, making the algorithm asymptotically optimal in the word RAM model with multiplication and division. The analysis is unconditional and requires neither the generalized Riemann hypothesis nor randomization.

Experimental results using a reference implementation support the correctness of the underlying computational procedures. The main contribution is theoretical asymptotic optimality rather than practical performance.

本稿では、奇素数 (p) に対し、有限体 (\mathbb{F}p) 上のすべてのLegendre楕円曲線 (E\lambda:y^2=x(x-1)(x-\lambda))、(\lambda\in\mathbb{F}_p\setminus{0,1}) の有理点数を、最悪時 (\Theta(p)) ワード演算および (O(p)) ワードの記憶領域で求める決定的アルゴリズムを提示する。

本アルゴリズムは、虚二次整環のイデアル類群作用を利用し、互いに同種な楕円曲線からなる多次元の箱を構成する。Schoofのアルゴリズムによる高価な点数計算を代表曲線に限定し、モジュラー多項式の関係を用いて符号付きFrobeniusトレースを伝播させる。さらに、箱の充填に関する議論によって代表曲線数を制限し、合成数を法とするFrobeniusトレースの一様な分布評価に基づく同種写像次数別の償却解析によって、残存する対数因子を除去する。

得られる計算量は明示的な出力に必要な下界と一致するため、本アルゴリズムは乗除算付きワードRAMモデルにおいて漸近的に最適である。また、その解析は無条件であり、一般化Riemann予想や乱択に依存しない。

参照実装による数値実験は、基礎となる計算手続きの正当性を支持する。本研究の主たる貢献は、実用上の高速化ではなく、理論的な漸近最適性の達成にある。
