# RELATORIO 62-K-ADV — Revisão adversarial por leitura da Pedra 62

**Candidato:** `c262bfc335b157b3318ef1764905b427bedb8d54` (pai único `ecc2e892f86ee37575785ac92c654ff510534381` = zenodo-v61)
**Data desta revisão:** 2026-12-14, 16:36 UTC (2026-12-15, 00:36 UTC+8, horário local da sandbox; 2026-12-14, 13:36 UTC−3, São Paulo)
**Revisor:** Kimi (Kairos), instância de revisão adversarial K-ADV
**Modalidade:** PRIMEIRA PASSAGEM — sem relatório, testes ou logs do construtor da Pedra 62 e sem o parecer da QA1. **Sem execução Lean nesta revisão** (sandbox sem toolchain Lean/lake/elan): toda a análise é por leitura adversarial dos fontes. Revisão não-cega: houve exposição a cabeçalhos de arquivo, comentários de doc e à mensagem de commit. Fontes do projeto lidas diretamente nos arquivos `.lean` (checkout do candidato e pasta FONTES do pacote, conferidas byte a byte entre si e contra os blobs Git); lemas da Mathlib foram lidos apenas pelo nome e pelo uso, sem reabrir a Mathlib.

---

## 1. Identificação do material e custódia

### 1.1 Pacote e fontes

Pacote `PEDRA62_PARA_KIMI.zip` (SHA-256 `20d179cfb7da5aefc1e2f277b561d585bd16aa622ff9d3e09651a1aef4400112`). Reconstrução offline conforme `RECONSTRUIR.md` (index-pack do `BASE/base61.pack`, marcador shallow, fetch do bundle): todos os checks do protocolo passaram; manifesto SHA-256 conferiu em todos os itens; diff fornecido é byte-idêntico ao diff reconstruído (+976/−1: três módulos novos e uma linha do lakefile).

Os três arquivos `.blob` do pacote são byte-idênticos aos blobs Git do candidato, e os 15 `.txt` de `LEITURA_TXT` são byte-idênticos aos `.lean` correspondentes de FONTES.

| Módulo | linhas | bytes | SHA-256 do arquivo | blob Git |
|---|---|---|---|---|
| `Phase3/LatticeGauge/TorusPeriodicity.lean` | 222 | 9.848 | `0d2c73474731ef71e979321c382ca6930a43d09dbe34945237785e1c6bd71217` | `9914283660a6504f6f08d5ed72a9be436858ed02` |
| `Phase3/LatticeGauge/ShiftedSquareSeparation.lean` | 479 | 22.728 | `a312bc2bac8f8e895cdc8101cc621a8b15f1e0715efddc68e6e48775f07d7cff` | `5ef6516c93eae89b2c1ffae868c877b9b3c24fa4` |
| `Phase3/LatticeGauge/SignWitness.lean` | 274 | 12.501 | `502a61f96efe3b3ecfb728ddb01d7e792f367a2f3e6f0e10703c2913c68f1d91` | `6b04549cf416719a7c7f4c99c3b533b010143991` |

Árvores do candidato (recomputadas em Python com nomes relativos à árvore — lição C2 da Pedra 60 — e conferidas contra `git rev-parse`): raiz `ae040ff826ac1570be094118a494f08ea264d0fd`, `Phase3` = `0c19bd132e64824e01b9a2048cb6f3d93e51b0b1`, `Phase3/LatticeGauge` = `4234b50e59bc7eee2da3b03c9eba564385ee911f`.

### 1.2 Commit, pai e remoto

Commit: autor/committer `Claude <noreply@anthropic.com>`, timestamp `1797118801` = 2026-12-12T23:40:01Z, mensagem "Stone 62: torus periodicity, the two-sign witness, and the shifted square before the half-turn". Assinatura SSH ed25519 **presente e não verificada** (nível de custódia L3, como nas pedras anteriores: não confundir hash de objeto Git com autenticação de autor). Pai `ecc2e892f86ee37575785ac92c654ff510534381` presente no remoto público como `HEAD`, `refs/heads/main` e `refs/tags/zenodo-v61` (conferido por `ls-remote` nesta data); o candidato `c262bfc3…` não consta no remoto (normal nesta fase). O lakefile (`Phase3/lakefile.toml`) teve exatamente uma linha alterada: o glob acrescenta `LatticeGauge.TorusPeriodicity`, `LatticeGauge.ShiftedSquareSeparation`, `LatticeGauge.SignWitness` — nenhum módulo anterior removido ou reordenado.

### 1.3 Aritmética de declarações vs. mensagem de commit

A mensagem de commit anuncia 82 declarações, 76 `#print axioms` in-file e 6 abbreviations. Contagem independente: TorusPeriodicity 12 declarações / 12 `#print`; ShiftedSquareSeparation 41 declarações / 35 `#print` / 6 abbrevs (`dir0`, `dir1`, `dir2` l.72–74, `sq` l.80, `sqSupport` l.83, `sqShift` l.86); SignWitness 29 declarações / 29 `#print`. Total 82 = 76 + 6. **Confere exatamente.** Higiene em nível de fonte: nenhum `sorry`, `native_decide` ou declaração `axiom` nos três módulos (apenas as notas de higiene dos cabeçalhos). Os 76 `#print axioms` não foram executados (sem Lean nesta revisão).

---

## 2. Eixo 1 — O que o predicado realmente pede (TorusPeriodicity × Translation)

**Material confrontado:** `HasLatticeMassGap` (Translation.lean l.177–185), `truncatedCorrelation` (Translation.lean l.132–135), `hasLatticeMassGap_iff` (TorusPeriodicity.lean l.151–189), `not_hasLatticeMassGap_of_variance_pos` (TorusPeriodicity.lean l.194–204), periodicidade (TorusPeriodicity.lean l.91–143).

**2.1. As duas direções do iff, confrontadas com Translation.lean.** O enunciado do iff reproduz o predicado publicado com fidelidade exata: mesma medida `μm`, mesmo `β`, mesmo `χ`, mesmo par de observáveis `wilsonLoop χ U x p` / `wilsonLoop χ ((translate d)^[k] U) x p`, mesma cota `Cc * Real.exp (-m * k)`. Na direção forward (l.159–185), fixados `x p d`, obtém-se `Cc` de `h x p d` e aplica-se a hipótese à progressão `k + j*N` (l.168); a periodicidade `truncatedCorrelation_translate_periodic` (l.135–143) reescreve o valor em `k + j*N` para o valor em `k`, e o limite `Cc * exp(-m(k+jN)) → 0` (l.173–183, via `Tendsto.const_mul`, `Tendsto.const_mul_atTop hm` com `hm : 0 < m`, e `Real.tendsto_exp_neg_atTop_nhds_zero`) força `|c| ≤ 0` por `ge_of_tendsto'` (l.184), logo `c = 0` (l.185). A direção backward (l.186–189) instancia `Cc = 0` e fecha por `simp`. Verificado o casamento de casts em `simpa [hc, Nat.cast_add, Nat.cast_mul]` (l.170).

**2.2. A constante NÃO pode variar com k, resíduo ou volta — e o candidato usa exatamente essa força.** Em `HasLatticeMassGap` (Translation.lean l.180–181), `∃ Cc` vem antes de `∀ k : ℕ`: `Cc` pode depender de `x`, `p`, `d`, mas é único para todos os `k`, incluindo todas as voltas `k + jN` no torus. É precisamente essa ordem de quantificadores que carrega a prova forward (l.161–168). Ataque tentado: se `Cc` pudesse variar com `k`, o predicado colapsaria em trivialidade (dado o bound a priori `|corr| ≤ 2C²` de Translation.lean l.141–146, bastaria `Cc_k = 2C²·e^{mk}`) — mas essa não é a definição publicada, e o candidato não a altera ("The published predicate is used, not redefined", cabeçalho l.27). Fiel.

**2.3. Uma função periódica não nula pode escapar? Não, dentro do predicado como enunciado.** A correlação como função de `k` é periódica de período `N` (translate_iterate_add_mul_self, l.121–128, mais truncatedCorrelation_translate_periodic, l.135). Um valor não nulo `c` em qualquer resíduo `k` repete-se em `k + jN` para todo `j`, enquanto a cota `Cc·e^{−m(k+jN)}` tende a zero. A fuga exigiria restringir o quantificador (por exemplo `k < N` ou `k ≤ N/2`); o predicado quantifica **todo** `k : ℕ`, e o candidato usa o predicado como está. A prova cobre cada resíduo diretamente (fixa-se o `k` arbitrário, l.160), sem precisar de decomposição em classes.

**2.4. N positivo e o domínio `List Step`.** `NeZero N` é hipótese em todos os enunciados e é usada de forma efetiva: `hNpos : (0:ℝ) < N` (l.171–172) alimenta `Tendsto.atTop_mul_const` — sem `N > 0` a progressão `k + jN` não iria a infinito e o argumento morreria. `N = 1` não é excluído e não precisa ser: `shift` é a identidade em `Fin 1`, `(translate d)^[1] = id` (translate_iterate_self, l.115–118), e o iff degenera corretamente em "toda autocorrelação em k = 0 é nula". O domínio `p : List Step` inclui o caminho vazio, caminhos não fechados e auto-intersectantes: para `p = []`, `holonomy U x [] = 1` (WilsonLoop.lean l.45) e o observável é a constante `χ 1`, cuja correlação truncada com qualquer observável é `0` pela linearidade de `gibbsExpectation` no numerador — o lado direito do iff é satisfeito automaticamente, sem obstrução escondida. Caminhos não fechados continuam observáveis legítimos (`χ` arbitrária, sem exigência de caráter de classe); o predicado e o iff se aplicam sem fricção.

**2.5. Excluir o predicado numa instância ≠ excluir o fenômeno físico.** `not_hasLatticeMassGap_of_variance_pos` (l.194–204) toma a autocorrelação em `k = 0` (via `h x p ⟨0, by omega⟩ 0` e `Function.iterate_zero`, l.201–202) e conclui `∀ m, ¬ HasLatticeMassGap … m` **naquela instância** `(μm, β, χ, N)`. Os cabeçalhos dizem exatamente isso e nada mais: "Nothing is said about other models, about an infinite-volume limit, about a mass gap, or about replacing the predicate" (TorusPeriodicity l.34–38); "it exhibits a case in which the published predicate cannot hold" (SignWitness l.39–42). A distinção instância/fenômeno está formalmente correta e documentalmente honesta.

**Resultado do eixo 1: sem defeito matemático.**

---

## 3. Eixo 2 — A testemunha é válida (SignWitness)

**Material confrontado:** `signLaw` (SignWitness.lean l.67–68), `instIsProbabilityMeasureSignLaw` (l.70–72), `signChar` (l.75), `measurePreserving_neg_signLaw` (l.91–97), `flip`/`flipEquiv`/`measurePreserving_flip` (l.107–141), `integral_eq_zero_of_odd` (l.149–154), `shift_dir1_ne` (l.160–169), `wilsonLoop_sqLoop_flip` (l.174–188), cadeia β = 0 (l.192–225), refutações (l.231–240); contra `gibbsExpectation`/`realZ` (Expectation.lean l.68–75), `configMeasure` (Expectation.lean l.60–65), `holonomy` (WilsonLoop.lean l.44–47).

**3.1. A lei das unidades de ℤ contra a medida produto e a normalização de Gibbs em β = 0.** `signLaw = ½·δ₁ + ½·δ₋₁` é medida de probabilidade por `ENNReal.inv_two_add_inv_two` (l.72: 2⁻¹ + 2⁻¹ = 1). A medida produto `configMeasure signLaw N` (Expectation.lean l.60–61) herda a instância de probabilidade (Expectation.lean l.63–65). Em β = 0: `gibbsWeight 0 χ U = Real.exp (-0 * S) = 1` (l.192–193), `realZ = ∫ 1 = 1` exatamente porque a medida é de probabilidade, e `gibbsExpectation … = ∫ f` (l.195–198). A cadeia fecha sem convenção oculta de divisão (denominador 1, não 0). A preservação da lei por negação (l.91–97) usa a **uniformidade**: o `map` da negação troca as duas deltas de peso ½, e `add_comm` fecha; uma lei enviesada quebraria o argumento — o peso ½ é estrutural, não decorativo.

**3.2. Negar o sinal ≠ tomar o inverso do grupo.** Em `ℤˣ`, o inverso de grupo é a identidade (`u⁻¹ = u`, pois `u² = 1` — usado em `signChar_mul_self`, l.80–83, via `Int.units_mul_self`). A involução do flip é a **negação** (`-U ℓ`, l.108): troca livre de pontos fixos entre as duas unidades. Se o flip usasse o inverso do grupo, seria o mapa identidade e a impariedade seria impossível; o candidato usa a negação e prova `signChar_neg` (l.77–78). Na holonomia, o fator negado está na frente e `simp [neg_mul]` (l.188) fatora o sinal — em `ℤˣ` (comutativo, −1 central), correto.

**3.3. O primeiro elo aparece exatamente uma vez — e `2 ≤ N` é estrutural.** Em `holonomy_sqLoop` (ShiftedSquareSeparation.lean l.145–149), o elo `(x, dir0)` aparece uma única vez, na frente, com expoente +1. As três demais posições são distintas dele: `(shift x dir0, dir1)` e `(x, dir1)` por direção (h2, h4, l.181–186, fechadas por `simp [flip]`), e `(shift x dir1, dir0)` por `shift_dir1_ne` (l.160–169), que **precisa** de `2 ≤ N`: em `Fin N`, `x.2.1 + 1 = x.2.1` implicaria `(1 : Fin N) = 0`, falso quando `1 < N` (`Fin.val_one'`, `Nat.mod_eq_of_lt hN`, l.164–168). Teste N = 2: `(1 : Fin 2) ≠ 0`, os quatro elos são distintos, a impariedade vale e a variância é 1 — a refutação é válida. Determinação de N = 1: `shift x dir1 = x`, o elo `(x, dir0)` apareceria duas vezes (uma direta, uma inversa), a holonomia colapsaria em `U(x,0)·U(x,1)·(U(x,0))⁻¹·(U(x,1))⁻¹ = 1` (comutativo), o loop seria a constante `1`, variância 0 — **nenhuma refutação seria possível**, e de fato todas as declarações dessa cadeia exigem `2 ≤ N` (l.174, 202, 219, 231). A hipótese está no lugar certo.

**3.4. Paridade, média, segundo momento, variância, retorno — e as convenções de integral.** Paridade: `wilsonLoop_sqLoop_flip` (l.174). Média zero: `gibbsExpectation_sqLoop_zero` (l.202–206) por simetria, sem enumeração do reticulado — `integral_eq_zero_of_odd` (l.149–154) combina `integral_flip` (incondicional, `MeasurePreserving.integral_comp`) com `integral_neg` (incondicional) e `linarith`; mesmo na convenção junk da integral de Bochner (0 para não integrável), a igualdade `∫f = −∫f` permanece válida — e aqui nem é junk: `f` é mensurável e |f| ≤ 1 sobre medida de probabilidade, logo integrável de verdade. Segundo momento: `gibbsExpectation_sqLoop_sq` (l.209–216), pointwise `signChar u * signChar u = 1`, e `∫ 1 = 1` pela instância de probabilidade. Variância: `truncatedCorrelation_sqLoop_self` (l.219–225) = 1 − 0·0 = 1 por `ring`. Retorno: o caminho fecha, `pathEnd_sqLoop` (ShiftedSquareSeparation.lean l.107–109, via `shift_comm` + `shiftBack_shift`). Refutação: `not_hasLatticeMassGap_signs` (l.231–234, qualquer `x`, `2 ≤ N`) e `not_hasLatticeMassGap_signs_four` (l.237–240, `N = 4`, origem) consomem o corolário do Eixo 1 com `one_pos`. Cadeia íntegra.

**3.5. Observação de higiene (não-defeito):** `gibbsExpectation_zero_eq` (l.195–198) re-enuncia localmente o lemma da base `gibbsExpectation_zero` (Beta0.lean l.40–46), aplicável a `signLaw` sem obstáculo. Duplicação de API de 3 linhas; ver §6, F-3.

**Resultado do eixo 2: sem defeito matemático.**

---

## 4. Eixo 3 — A geometria da costura (ShiftedSquareSeparation, G1–G2)

**Material confrontado:** `sq`/`sqSupport`/`sqShift`/`sqLoop` (l.72–89), `pathEnd_sqLoop` (l.107), `holonomy_sqLoop` (l.145), `dependsOnlyOn_sqLoop` (l.162–171), potencial `c3` e `cd` (l.187–309), `sqSupport_disjoint` (l.314–326), `walkBarrierSeparated_sq` (l.333–355) e `_half` (l.358–360); contra `plaqLinkSet`/`plaquetteGraph`/`plaquetteShareLink` (PlaquetteConnectivity.lean l.40–65), `plaquetteTouchesRegion` e `WalkBarrierSeparated` (WalkSeparation.lean l.42–53), `plaquette` (Basic.lean l.40–41), `holonomy` (WilsonLoop.lean l.44–47).

**4.1. O suporte do caminho orientado, incluindo as duas arestas negativas.** O loop `sqLoop = [(dir0,+),(dir1,+),(dir0,−),(dir1,−)]` (l.89): os passos para trás contribuem inversos lidos em elos recuados — `(U (shiftBack (shift (shift x dir0) dir1) dir0, dir0))⁻¹ = (U (shift x dir1, dir0))⁻¹` e `(U (x, dir1))⁻¹` (WilsonLoop.lean l.47, com `shift_comm` + `shiftBack_shift`). `holonomy_sqLoop` (l.145–149) confirma: a holonomia é `U(x,0)·U(x+0,1)·(U(x+1,0))⁻¹·(U(x,1))⁻¹`, exatamente `plaquette U x dir0 dir1` (Basic.lean l.40–41). O suporte da dependência cobre exatamente esses quatro elos — os dois inversos incluídos (m3, m4 em `dependsOnlyOn_sqLoop`, l.169–170) — e coincide com `plaqLinkSet (sq x)` (PlaquetteConnectivity.lean l.40–43). Arestas negativas contabilizadas: o que muda é o valor (inverso), não o elo lido.

**4.2. Tentativa de atalho pela costura e por vértices ignorados no desenho físico.** O `plaquetteGraph` (PlaquetteConnectivity.lean l.57–65) tem por vértices **todos** os triples `(x, μ, ν)` — inclusive degenerados (`μ = ν`) e invertidos (`μ > ν`), que um desenho de "plaquetas físicas" (`μ < ν`) omitiria. Um atalho por esses vértices quebraria a cota se a mudança de `c3` por aresta pudesse exceder 1. Não pode: `c3_step_of_shareLink` (l.249–263) cobre **qualquer** par que compartilha um elo — o elo compartilhado tem `c3 ∈ {c3 r, c3 r+1} ∩ {c3 r', c3 r'+1}` (c3_of_mem_plaqLinkSet, l.191), e os quatro casos dão igual, +1 ou −1 (l.257–263, incluindo `add_right_cancel` no caso diagonal). `cd_le_of_walk` (l.277–287) telescópica a perda por indução. Plaquetas degeneradas e invertidas estão cobertas pelo mesmo lemma. **O atalho não existe; a cota vale para todo passeio do grafo ambiente.**

**4.3. Incidência nas duas extremidades, subtração natural e o +1.** A incidência é por elo compartilhado (`plaquetteTouchesRegion`, WalkSeparation.lean l.42–44), e cada extremidade contribui no máximo uma unidade de folga em `c3`: `cd_le_one_of_touches` (l.290–305) na ponta próxima (hp1, l.336) e `hneg` (l.347–352, via `val_add_cases` e `cd(−u) = cd u` extraído por `omega`) na ponta distante. A contabilidade final: `k = cd(k) ≤ cd(c3 q − c3 x) + 1 ≤ (1 + length) + 1` (htri l.342–346 com `cd_natCast_of_two_mul_le`, l.307–309, que precisa de `2k ≤ N`; hw l.338 via `cd_le_of_walk`), logo `k − 1 ≤ length + 1` (omega, l.354–355). O `+1` na definição de `WalkBarrierSeparated` (WalkSeparation.lean l.53) é o que torna a forma final `k − 1 ≤ length + 1` equivalente a `k ≤ length + 2` — as duas folgas de toque. Subtração natural: para `k = 0`, `k − 1 = 0` em ℕ e o enunciado é vacuamente verdadeiro (suportes coincidentes admitem passeio de comprimento 0 e `0 ≤ 0 + 1`); nenhum wrap-around, pois `hfar` é derivado de `k ≤ cd + 1` por omega em ℕ (l.353–354). Correto.

**4.4. A bateria pedida: 0, 1, meia-volta par, último passo antes da meia-volta ímpar, N−1, N.**

- **k = 0:** excluído de G4 por `hk0 : 1 ≤ k` (l.392); `walkBarrierSeparated_sq` vale vacuamente (n = 0); `sqSupport_disjoint` corretamente exclui (precisa `0 < k`, l.314) — em k = 0 os suportes coincidem e a correlação é a variância.
- **k = 1:** suportes disjuntos (N ≥ 2), mas a plaqueta `(x, dir1, dir2)` toca **ambos** os suportes (elo `(x,dir1)` no primeiro, elo `(shift x dir2, dir1)` no segundo) — passeio de comprimento 0 existe, logo `n ≤ 1` é o teto e o candidato declara `n = k − 1 = 0`. Verdadeiro, não ótimo (ver 4.6).
- **Meia-volta par (2k = N):** incluída por `hk : 2*k ≤ N` e explicitada em `walkBarrierSeparated_sq_half` (l.358–360); `cd_natCast_of_two_mul_le` vale com igualdade (`k ≤ N − k` ⟺ `2k ≤ N`). Os dois quadrados antipodais na coordenada 2 ficam a parâmetro `k − 1` — correto.
- **Último passo antes da meia-volta ímpar (2k = N − 1):** incluído (`2k ≤ N`), `cd((k : Fin N)) = k` preservado. Correto.
- **k = N − 1:** exige `2(N−1) ≤ N`, ou seja `N ≤ 2` — só sobrevive `N = 2, k = 1`, caso em que a distância cíclica real é 1 (pelo outro lado da costura) e o parâmetro declarado é 0. Para N ≥ 3, corretamente excluído: pela costura os suportes se aproximam de novo.
- **k = N:** excluído (`2N ≤ N` impossível para `N ≥ 1`) — necessariamente: os suportes voltam a coincidir (periodicidade do Eixo 1). O predicado completo exigiria exatamente esses `k` grandes; o módulo não os reivindica (coerente com o veredito dos Eixos 1–2 de que o predicado falha).

**4.5. Disjunção ≠ separação — as duas hipóteses da v50 são distintas e ambas dischargadas.** `sqSupport_disjoint` (l.314–326: elo compartilhado forçaria `(k : Fin N) = 0`, contra `0 < k < N` via `Fin.val_cast_of_lt`) alimenta `hss'`; `walkBarrierSeparated_sq` alimenta `hsep`. Em k = 1 há disjunção com separação nula — os dois conceitos não se implicam, e o candidato prova os dois independentemente. Correto.

**4.6. Parâmetro suficiente vs. otimalidade — análise independente.** O cabeçalho declara: "The loss of one unit (`n = k − 1`) is what this potential certifies; it is NOT claimed optimal" (l.35–36). Verificação independente da folga: o passeio explícito `r_j = ((shift · dir2)^[j] x, dir1, dir2)`, `j = 0 … k−1`, tem comprimento `k − 1` (consecutivos compartilham o elo `(shift^{j+1} x, dir1)`; distintos pois N ≥ 2; `r_0` toca o primeiro suporte em `(x, dir1)` e `r_{k−1}` toca o segundo em `(shift^k x, dir1)`), logo o parâmetro ótimo é `≤ k`. E uma análise de pontas mais fina que `cd_le_one_of_touches` — os conjuntos exatos `c3 p ∈ {c3 x, c3 x − 1}` e `c3 q ∈ {c3 x + k, c3 x + k − 1}` (direto de `c3_of_mem_plaqLinkSet` + `c3_of_mem_sq`, sem lemmas novos) — dá `length ≥ cd(c3 q − c3 p) ≥ k − 1` em todos os casos (incluindo a meia-volta, onde `cd(k+1) = k − 1`). Logo o comprimento mínimo é **exatamente** `k − 1` e o parâmetro ótimo seria `n = k`. O candidato declara `n = k − 1`: **válido, um abaixo do ótimo, com a não-otimalidade explicitamente declarada** — custo de um fator `e^{1/2}` na constante de G4, absorvido. Nenhum contraexemplo à cota declarada é possível: a cota é mais fraca que o ótimo. Tentativas de contraexemplo com `N, x, k` e testemunha concretas (k = 1 com o tocador comum; meia-volta N = 4, k = 2 com a cadeira `r_0 → r_1`; N = 2, k = 1) confirmam os valores acima em vez de violá-los. Classificação: sugestão futura (§6, F-1), não defeito.

**Resultado do eixo 3: sem defeito matemático; uma folga de uma unidade, declarada, registrada como sugestão futura.**

---

## 5. Eixo 4 — Onde o volume aparece (G4 × v50)

**Material confrontado:** `abs_truncatedCorrelation_sqLoop_le` (l.389–410) e `_uniform` (l.414–438), `supportLinkFinset_sq`/`card_supportLinkFinset_sq_le` (l.364–375); contra `abs_gibbsCovariance_le_local_exp_decay` (CovarianceDecay.lean l.380–474), `gibbsCovariance_eq_truncatedCorrelation` (ObservableBlockFactorization.lean l.51–54, `rfl` contra `gibbsCovariance` de FiniteBetaResponse.lean l.35–39 e `truncatedCorrelation` de Translation.lean l.132–135 — ponte definicional genuína), `supportLinkFinset` (CovarianceCoreLocalBudget.lean l.46–52), `DependsOnlyOn` (Beta0.lean l.51–52), `measurable_wilsonLoop` (WilsonExpectation.lean l.55–58).

**5.1. Reaplicação da v50, hipótese por hipótese** (ordem da assinatura de `abs_gibbsCovariance_le_local_exp_decay`, CovarianceDecay.lean l.381–390):

| hipótese da v50 | fornecida por | conferência |
|---|---|---|
| `hβ : 0 ≤ β` | hipótese do teorema (l.390) | ✓ (sinal de β correto: regime β ≥ 0) |
| `mχ : Measurable χ` | hipótese (l.390) | ✓ |
| `hχabs : ∀ g, |χ g| ≤ 1` | hipótese (l.391) | ✓ |
| `hsmall : β ≤ 1/40000` | hipótese (l.391) | ✓ |
| `Disjoint s s'` | `sqSupport_disjoint x hk0 hkN` (l.403) | ✓ `hkN : k < N` derivado em l.400 |
| `DependsOnlyOn f s` | `dependsOnlyOn_sqLoop χ x` (l.404) | ✓ f = loop em x, s = sqSupport x |
| `Measurable f` | `measurable_wilsonLoop mχ x sqLoop` (l.404) | ✓ |
| `DependsOnlyOn g s'` | `dependsOnlyOn_sqLoop_translate χ x k` (l.405) | ✓ g = loop na configuração transladada, s' = suporte transladado |
| `Measurable g` | meta adiada, fechada em l.409–410: `simp only [wilsonLoop_sqLoop_translate_iterate]` reduz a `measurable_wilsonLoop` no sítio transladado | ✓ |
| `0 ≤ Cf`, `0 ≤ Cg` | `zero_le_one` ×2 (l.406) | ✓ Cf = Cg = 1 |
| `|f| ≤ Cf`, `|g| ≤ Cg` | `abs_wilsonLoop_le_one hχabs` ×2 (l.406–407) | ✓ (l.181–183: `|χ(holonomy)| ≤ 1`) |
| `WalkBarrierSeparated s s' n` | `walkBarrierSeparated_sq x hk` (l.408) | ✓ n = k − 1 |

A reescrita `← gibbsCovariance_eq_truncatedCorrelation` (l.401) conecta a conclusão à v50; a ponte é `rfl` entre definições idênticas (verificada nas duas fontes). O lado direito do enunciado espelha a forma da v50 (`3 * (1 * 1) * Real.exp (6 * (|s| + |s'|)/113) * Real.exp (-((k-1:ℕ):ℝ)/2)`, l.396–399), com o cast de subtração natural `((k − 1 : ℕ) : ℝ)` casando com `(n : ℝ)` para `n := k − 1` — para `k ≥ 1` é o inteiro `k−1` sem truncamento patológico.

**5.2. Constante, taxa e cardinalidade.** Taxa: `exp(−n/2)` com `n = k − 1` — taxa 1/2 por unidade de separação; por unidade de `k`, também 1/2. Constante: `3·Cf·Cg·e^{6D/113}` com `Cf = Cg = 1` e `D = |s| + |s'| ≤ 4 + 4 = 8` (card_supportLinkFinset_sq_le, l.371–375, via `Finset.card_le_four` sobre o insert de quatro elos), dando a versão uniforme `3·e^{48/113}·e^{−(k−1)/2}` (l.414–438; `hexp` por `Real.exp_le_exp` + `linarith`, `gcongr` com `hpos`, l.427–437). **A cota de cardinalidade é uma igualdade para todo N? Não** — e o módulo não afirma que seja: `card_le_four` é cota superior; em `N = 1` os elos colapsam (`(x,dir0)` e `(x,dir1)` apenas, card = 2); a igualdade card = 4 vale para `N ≥ 2`. Como `N = 1` é vacuo em G4 (`1 ≤ k ∧ 2k ≤ 1` impossível), a constante uniforme `e^{48/113}` é conservadora onde importa. Honesto como "at most four links" (l.370–371).

**5.3. Hipóteses escondidas de separação/simetria?** Não. `WalkBarrierSeparated` é vacuamente verdadeiro para pares inalcançáveis (WalkSeparation.lean l.12–13: "correctly VACUOUS"), mas aqui os pares são alcançáveis (passeio explícito do Eixo 3) e a cota vale para todos os passeios; a disjunção é provada (não assumida); nenhuma simetria extra do reticulado é invocada além de `shift_comm`/`shiftBack_shift` da base. A v50 exige `[Fintype (Site N)]` e `[NeZero N]` — ambos presentes (l.68, 389).

**5.4. Qual par de observáveis e quais k são controlados; a estimativa pode alegar convergência com N crescendo e k fixo?** O par é exatamente o do predicado `HasLatticeMassGap` para `p = sqLoop`, `d = dir2`: `wilsonLoop_sqLoop_translate_iterate` (l.153–159) identifica o loop lido na configuração transladada com o loop lido no sítio transladado. Controlados: `1 ≤ k` e `2k ≤ N`. Não controlados: outros loops, outras direções (simetria reticular as tornaria análogas, mas o enunciado formal é só para `dir2`), e `k > N/2` — impossíveis de controlar por causa da periodicidade. **A estimativa sozinha NÃO pode alegar convergência quando N cresce com k fixo:** a cota é uniforme em `N` e `x` mas constante em `N` — para `k` fixo ela não decai; e `k → ∞` força `N → ∞` com o retorno periódico em `k = N`. O que a estimativa dá é o clustering exponencial em volume finito **deste par**, com constantes explícitas livres de volume. O módulo reivindica exatamente isso: "Finite volume, one pair of squares; no uniformity in the loop, no limit, no gap" (l.387–388; cabeçalho l.46–50). Coerência com a refutação: no modelo de sinais a β = 0, a correlação para `k ≥ 1` com suportes disjuntos é exatamente 0 (produto de medidas, fatoração de Beta0) e a cota é trivialmente satisfeita; o predicado morre em `k = 0`, fora do alcance de G4. Os três módulos se encaixam sem tensão.

**5.5. Algo que exceda o tipo formal?** Verificados os "what is and is not claimed" dos três cabeçalhos contra os enunciados: fiéis. Dois registros de documentação: (i) a frase "constants independent of `N`, `x` and `k`" (l.412–413) refere-se ao prefator `3·e^{48/113}` — o fator de decaimento obviamente carrega `k`; a fórmula ao lado elimina ambiguidade real (nit de redação, §6, F-4); (ii) o cabeçalho de SignWitness diz que os três elos são distintos do primeiro "(2 ≤ N)" (l.27–28) — estritamente, só uma das três distinções usa `2 ≤ N`; as outras duas são por direção (nit de redação, absorvido em §6, F-4).

**Resultado do eixo 4: sem defeito matemático.**

---

## 6. Achados classificados

**Defeitos matemáticos:** nenhum.

**Documentação:**
- F-4 (nit, sem impacto): "constants independent of `N`, `x` and `k`" (ShiftedSquareSeparation l.412–413) — precisão: o prefator é independente; o fator `exp(−(k−1)/2)` depende de `k`. E "(2 ≤ N)" no cabeçalho de SignWitness (l.27–28) qualifica estritamente apenas uma das três distinções de elos. Nenhum dos dois gera leitura falsa do conteúdo formal.

**Custódia:** nenhuma ocorrência. Manifesto, protocolo de reconstrução, diff, árvores (recomputadas com nomes relativos à árvore e conferidas contra `git rev-parse`), blobs, `.txt` de leitura, pai público e aritmética 82/76/6 — todos limpos. Assinatura SSH presente e não verificada (L3, como nas pedras anteriores; não é autenticação de autor).

**Sugestões futuras (não bloqueiam):**
- F-1: `walkBarrierSeparated_sq` (ShiftedSquareSeparation l.333) certifica `n = k − 1`; o ótimo é `n = k`. Caminho: conjuntos de ponta exatos `c3 p ∈ {c3 x, c3 x − 1}`, `c3 q ∈ {c3 x + k, c3 x + k − 1}` (de `c3_of_mem_plaqLinkSet` + `c3_of_mem_sq`, sem lemmas novos) dão `length ≥ k − 1`; o passeio-testemunha `r_j = ((shift · dir2)^[j] x, dir1, dir2)`, `j = 0 … k−1`, realiza a igualdade. Ganho: fator `e^{1/2}` na constante de G4. O módulo já declara a não-otimalidade (l.35–36).
- F-2: `card_supportLinkFinset_sq_le` é estrita em `N = 1` (card = 2); irrelevante para G4 (N = 1 vacuo), registrado apenas como precisão.
- F-3: `SignWitness.gibbsExpectation_zero_eq` (l.195) duplica `Beta0.gibbsExpectation_zero` (l.40); consumir o lemma da base.

---

## 7. O que não pôde ser confirmado

1. **Sem execução Lean nesta revisão:** os 76 `#print axioms` in-file não foram executados; a ausência de axiomas além do trio padrão da Mathlib não foi verificada no kernel — verificada apenas em nível de fonte (nenhum `sorry`, `native_decide`, `axiom` de projeto; todas as provas lidas na íntegra).
2. **Lemas da Mathlib** foram lidos pelo nome e pelo uso (`ge_of_tendsto'`, `Tendsto.*`, `MeasurePreserving.integral_comp`, `measurePreserving_pi`, `integral_neg`, `ENNReal.inv_two_add_inv_two`, `Int.units_mul_self`, `Int.units_eq_one_or`, `Finset.card_le_four`, `Fin.val_cast_of_lt`, `Nat.mod_eq_of_lt`, etc.), sem reabrir os fontes da Mathlib; o pin `9837ca9d…` é o mesmo desde a Pedra 58 (lake-manifest inalterado, SHA-256 `c376bbe9…1227`).
3. **A base** `ecc2e892…` (zenodo-v61) é tomada como auditada pela cadeia de pedras anteriores (PASS da Pedra 61); suas interfaces foram relidas apenas no ponto de uso.
4. **Assinatura SSH** do commit não verificada (sem `allowedSignersFile`): custódia L3 — integridade de conteúdo sim, autoria criptográfica não.

---

## 8. Veredito

**PASS NO ESCOPO** para o candidato `c262bfc335b157b3318ef1764905b427bedb8d54`.

Fundamentação: (i) custódia limpa em todos os itens verificáveis offline, com árvores recomputadas conferindo contra `git rev-parse` e pai público `ecc2e892…` = zenodo-v61/main/HEAD; (ii) Eixo 1 — o iff com o predicado publicado é fiel nas duas direções, a ordem de quantificadores (`∃ Cc` antes de `∀ k`) é usada corretamente, `N > 0` é hipótese efetiva, e nenhuma função periódica não nula escapa do predicado como enunciado; (iii) Eixo 2 — a testemunha é válida: lei uniforme das unidades de ℤ, flip por negação (não por inverso de grupo), primeiro elo lido exatamente uma vez, `2 ≤ N` estrutural e corretamente exigido, variância 1 computada sem convenções ocultas; (iv) Eixo 3 — a geometria da costura resiste ao ataque por vértices degenerados/invertidos do grafo ambiente, as duas arestas negativas estão contabilizadas no suporte, a bateria `0, 1, 2k = N, 2k = N−1, N−1, N` comporta-se como declarado, e a única folga (parâmetro `k − 1` contra o ótimo `k`) está explicitamente declarada como não-otimalidade; (v) Eixo 4 — a aplicação da v50 casa hipótese por hipótese (mensurabilidade, dependência em suportes, majorantes 1, `0 ≤ β ≤ 1/40000`, constante `3·e^{6D/113}`, taxa `1/2`), a cota de cardinalidade é honestamente "no máximo quatro", e o módulo não reivindica limite, gap nem convergência com `N` crescendo a `k` fixo — o que a estimativa não sustentaria.

Primeira passagem preservada: este parecer não altera candidato, pacote ou base; eventuais correções a este relatório serão entregues como erratas em arquivos separados, citando este documento.

HARD STOP.
