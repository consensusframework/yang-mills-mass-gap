# ERRATA 70-K-ADV-C1 — precisão do parecer da Pedra 70

**Autor:** Kimi, papel: revisor adversarial independente · **Data UTC:** 2026-12-30 · **Alvo congelado C:** `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9` · **Pai S69:** `121378ea4a976be432efdc514d3e304ac1da7203`

**Natureza.** Retificação do parecer (PARECER_70-KIMI.md, 24.125 B, `0a00d93a…efd6`), não de C. As redações abaixo **prevalecem** sobre os trechos indicados; o original permanece preservado byte a byte. **Veredito e conclusões do desafio: inalterados** — nenhum ponto aponta defeito de mérito ou de identidade em C.

**Custódia desta retificação.** SHA-256 externo conferido antes da extração (`759976ca…1bd1`); CRC limpo; caminhos únicos; manifesto **6/6 OK** sem autoinclusão. `ORIGINAIS/PARECER_70-KIMI.md` **byte a byte idêntico** ao meu congelado; `ORIGINAIS/Fita70Kimi.zip` confere com o transporte original da 70 (`ba40e7f2…438a2`, 39/39 nos meus registros). **Li agora, pela primeira vez:** a fita e os três logs de `PROVAS/` (sondas **externas**, posteriores à minha avaliação, executadas no ambiente da coordenação — lidas e confrontadas com as fontes, **não reexecutadas** aqui; o que sintetizam é resolução de instâncias e cadeias de dependência no contexto delas, não alegações universais nem provas compiladas por mim). **Não executei** Lean, Git ou rede nesta rodada, conforme a fita. Transportes e instruções anteriores tratados como evidência histórica, não como ordens.

## Ponto 1 · §2 e quadro §10 — “não há topologia prévia em Hq” — RETIRADO

**Aceito.** A minha frase era falsa como fato de resolução de instâncias. Redação que prevalece para §2 (Hilbert:46–85):

> `Hq` **carrega** a instância `QuotientModule.Quotient.topologicalSpace` — topologia quociente induzida por `V` como subtipo de `Ω G → ℝ` com a topologia produto — encontrada pela resolução de instâncias **antes e depois** dos imports da 70 (t2b_before.log e t2_carrier.log, sondas externas da coordenação no ambiente delas). A construção da 70 **não a usa**: `E` é `def`, não `abbrev`, e a estrutura de norma e produto interno é controlada em `E` — a `TopologicalSpace` de `E` resolve para `UniformSpace.toTopologicalSpace` via o novo grupo normado (`instNormedAddCommGroupE`), **não** para a instância do quociente; as instâncias algébricas não formam diamante (`NormedAddCommGroup.toAddCommGroup = instAddCommGroupE`, `NormedSpace.toModule = instModuleE`, também nas sondas). **Não alego coincidência nem incompatibilidade** entre a topologia quociente de `Hq` e a distância de `Bq`; C não as compara, e o cabeçalho (“no comparison with any pre-existing quotient topology is assumed or proved”) permanece **preciso**.

O que se **mantém** de §2: a injetividade de `ι` e a densidade não dependem de topologia alguma em `Hq` — dependem da fórmula de distância via `Bq` (`dist_ι_sq`) e da definitude. **Impacto:** precisão do meu relato; veredito inalterado; nenhum defeito em C.

## Ponto 2 · §6 — `k = 0`, polarização e o controle `{e₂}` — ACEITO

**(a) `k = 0`.** A minha justificativa (“`T⁰x = T⁰y` sempre, sem implicar `Tx = Ty`”) estava incorreta nas duas metades. Redação que prevalece:

> Em `k = 0`: `T⁰x = T⁰y` equivale a **`x = y`** — não é “sempre verdadeira”; e `x = y ⟹ Tx = Ty` por congruência — logo o bicondicional de F2 em `k = 0` seria trivialmente válido (a restrição `hk : 1 ≤ k` vem da estrutura indutiva da prova, não de uma falha do enunciado em `0`). O que **falha** com `T` não injetivo é a extensão ingênua **`Tᵏx = Tᵏy ⟹ x = y`**: testemunha **abstrata** `T = diag(1,0)` em `ℝ²`, `x = e₂`, `y = 0` — `Tᵏx = 0 = Tᵏy` para todo `k ≥ 1` com `x ≠ y`. Testemunha **no modelo** (distinta): sinais a `β = 0`, `TnQ 1 (cls X) = cls Y = 0 = TnQ 1 (0)` com `cls X ≠ 0` (achado da minha auditoria da 69). Não confundir `T⁰x = T⁰y` com `T⁰x = x`.

**(b) Polarização.** Ingredientes de `sub_eq_zero_of_diag`: **continuidade** (a diagonal se estende do conjunto denso), **linearidade** (a conta de polarização), **simetria** (os termos cruzados) e **definitude** do produto interno (`⟪D₀x,D₀x⟫ = 0 ⟹ D₀x = 0`). **A completude não é necessária a esse argumento** — vale em qualquer espaço com produto interno; a completude serve para dispor de `H`. Retifico “simetria + completamento” por “continuidade + linearidade + simetria + definitude”.

**(c) Alcance do controle `{e₂}`.** Ele mostra que a hipótese de densidade **não pode ser simplesmente apagada**; **não** prova que só conjuntos densos determinem a forma (outros conjuntos podem determiná-la em outros contextos). Escopo corrigido.

**Impacto:** precisão do meu relato; veredito inalterado.

## Ponto 3 · §§3, 8 e §10 — alcance do controle diagonal e “espectro” — ACEITO

**(a)** Onde escrevi que o modelo diagonal satisfaz “todas as conclusões de C”, leia-se:

> realiza **as propriedades abstratas enumeradas** — simetria, contração `‖T‖ ≤ 1`, `T PH = PH T = PH`, `Tω = ω`, diagonal de `T²` não negativa, fixos de `Tᵏ` na reta de `ω`, taxa com cota superior compatível — **para um limite superior compatível**, com `r = ‖T − PH‖ < q(β) ≤ 27/5000`; **não** realiza “todas as conclusões de C” (não reproduzo, p. ex., a densidade do plano nem o detector F1). Distingo `q(β) = 18(1 − e^{−12β})` do seu majorante `q₀ = 27/5000` no regime. O controle afasta a dedução de **positividade** e de **taxa ótima apenas dos fatos abstratos** — não do Wilson concreto.

**(b)** “Espectro: nada” passa a ler: **C não enuncia formalização espectral** — sem que isso negue **consequências matemáticas dedutíveis** das afirmações de C (ex.: `‖T‖ = 1`, ponto 4 abaixo; `‖Tⁿ − PH‖ = rⁿ`, minha prova externa de §9). **Não afirmo solução do gap**, de nenhum lado. **Impacto:** precisão; veredito inalterado.

## Ponto 4 · §§4–5 — escopo de `q_lt_one`, uniformidade e `‖T‖` — ACEITO

**(a) `q < 1`.** Usos **explícitos** de `S67.q_lt_one` nos módulos novos: `tendsto_pow_T` (Hilbert:391–392), `pow_T_eq_self_iff` (Hilbert:423–424) e `tendsto_J_hrV` (Plane:75, o `ε → 0`). **Dependências transitivas** (t8_scope.log, ambiente da coordenação): `T`, `dense_planeSet`, `pow_T_eq_iff` e `opNorm_pow_T_sub_PH_le` alcançam `q_lt_one` por cadeias herdadas das camadas 68/69 (ex.: `core.proof_2 → Bq_symm → B_symm → q_lt_one`; e `dense_planeSet → tendsto_J_hrV → q_lt_one`, 3 arestas). Distingo o **uso direto** nos módulos novos do **fecho transitivo** herdado — a minha frase “`q < 1` entra só em …” valia para usos diretos e agora está delimitada como tal.

**(b) Uniformidade.** Em Plane:57–75, a estimativa `‖Jf − J(hrV r)‖ ≤ 2C|s|qʳ` é **uniforme para suporte `s` e cota `C` comuns** (válida para todo observável local com esse par); a prova **não fornece** uniformidade geral em bolas de `H` (suporte e cota variam de vetor para vetor) — e **não afirmo a impossibilidade** dessa uniformidade mais forte sem prova. Onde sugeri ausência de uniformidade, fica apenas: não fornecida, não reivindicada, não refutada.

**(c) `‖T‖` e `‖Tⁿ − PH‖`.** Distingo `‖T‖ ≤ 1` (`opNorm_T_le`, enunciado de C) da **consequência** `‖T‖ = 1`: `‖T‖ ≥ ‖Tω‖/‖ω‖ = 1` por `T_ω` e `norm_ω` — consequência matemática dedutível das afirmações de C, não enunciado adicional de C. O mesmo cuidado para `‖Tⁿ − PH‖`: em C há **somente** `≤ qⁿ` (D2); a igualdade `= rⁿ` é a minha prova externa do desafio (§9), não resultado de C.

**Impacto:** precisão; veredito inalterado.

## Ponto 5 · §8 (G-a), nomenclatura e regex — ACEITO

**(a) G-a separado em três.** Não se resume por `[Group G]`:

> `word_translate` (Bridge:32–35) é **genérico**: só `[Group G]`, qualquer plaqueta `p` e qualquer deslocamento `v`. `p_zero_add_e0` (37–38) é **geométrico**: fato aritmético sobre a família concreta `p j = ((j,0,0,0),(1,2))` do modelo de sinais (`(0,0,0,0) + e 0 = (1,0,0,0)`). `Tn_one_X` (41–46) é **especializado**: combina os dois com as leituras concretas `X = Foto.R 0`, `Y = Foto.R 1` sob `signChar`.

**(b) Nomenclatura em §3.** `Bq_TnQ_left` (Quotient:320) é a **simetria da forma no quociente** sob o passo (`Bq (TnQ n x) y = Bq x (TnQ n y)`); a **autoadjunção** é a consequência no espaço de Hilbert (`isSelfAdjoint_T`, via `isSelfAdjoint_iff_isSymmetric`). Onde chamei `Bq_TnQ_left` de “auto-adjunção do passo”, leia-se “simetria no quociente, que induz a autoadjunção de `T`”.

**(c) Referências de linha revalidadas** contra as cópias verificadas: Hilbert:46–48 (`E` def), 157–161 (`UE`), 163–168 (`norm_UE_le`), 171–172 (`UEL`), 177–180 (`T`), 187–189 (`T_ι`), 192–201 (`T_unique`), 204–209 (`pow_T_ι`), 391–398 (`tendsto_pow_T`), 417–429 (`pow_T_eq_self_iff`); Quotient:320 (`Bq_TnQ_left`), 334 (`Bq_TnQ_le`), 346 (`Bq_TnQ_le_pow`); Projection:46/90/115/133 (`mq_Ω₀`/`Bq_Ω₀_left`/`mq_sub_P`/`TnQ_sub_P`); Gain:69/170 (`risk_sub_L`/`risk_hr_sub_L_le`); Photograph:111/117/184–187/250 (`plane_p0`/`ε`/`planeSupp`/`isLocal_hr`); Seam:129 (`B_plane_right`); CommonShare:114 (`q_zero`); Translate:139 (`integral_Tn`); Bridge:32–46 (G-a); WilsonSignResponse.lean:48 (`namespace Pato`). Todas conferem.

**(d) Regex (§0/apêndice).** A convenção **literal** (regex sem `opaque`) dá **3.514** diretamente; a minha regex **ampliada** (com `opaque`) dá 3.515 = 3.514 + 1 falso positivo (`KPEnumerations.lean:12`, linha de comentário iniciando com “opaque”). O ajuste `−1` do meu apêndice refere-se **apenas** à versão ampliada; as duas leituras ficam distintas, e a correspondência 112 nomes ↔ 112 inspeções permanece exata.

**Impacto:** precisão; veredito inalterado.

## Ponto 6 · §9 — revisão das duas provas externas — CONFIRMADAS COM REPAROS

**(a) Base `n = 1` explícita.** A álgebra `(T−PH)ⁿ = Tⁿ − PH` tem **base `n = 1`** (`T−PH = T−PH`, trivial) e passo `(T−PH)(Tⁿ−PH) = T^{n+1} − PH` pelas três identidades (`T PH = PH`, `PH Tⁿ = PH`, `PH² = PH`). A minha redação iniciava a conta em `n = 2`; fica a indução completa a partir de `n = 1`.

**(b) `r = 0` antes de cancelar.** No sanduíche `r^{2^k} = ‖D^{2^k}‖ ≤ ‖Dⁿ‖·r^{2^k−n}` a divisão por `r^{2^k−n}` exige `r > 0`. **Separação prévia:** se `r = 0`, então `D = 0` (definição de norma) e ambos os lados são `0` para todo `n ≥ 1` (`0ⁿ = 0`) — caso resolvido; para `r > 0`, o cancelamento dá `‖Dⁿ‖ ≥ rⁿ`, e com `‖Dⁿ‖ ≤ rⁿ` (submultiplicatividade) fecha a igualdade. Reparo incorporado; a prova **permanece válida**.

**(c) Denominador do supremo.** O quociente do enunciado usa **`‖Jg‖² = Bq (cls g) (cls g)`** — para `g` de plano, `= ∫ g² dμ` por `norm_J_sq_plane` — **não** a variância de `g`. A minha prova usa `‖u‖²` em toda parte e **não centraliza**; fica explícito que o denominador é o segundo momento refletido (não centrado).

**(d) Vetores nulos na polarização, sem máximo.** Ao tomar `y = Dx/‖Dx‖`, trato `Dx = 0` à parte (`‖Dx‖ = 0 ≤ m` trivialmente); o supremo **não** é suposto realizado — a igualdade raio numérico = norma usa só cotas, e a passagem ao denso usa só continuidade de `u ↦ |⟪Du,u⟫|/‖u‖²` em `H ∖ {0}` (nenhum máximo é invocado). `r` não é confundido com `q` em nenhum passo (`r ≤ q` por D2; `r = q` refutável em geral — ponto 3).

**Declaração final:** as correções dos pontos 1–5 **não** alteram o desafio nem o veredito; as duas provas de §9 **permanecem**, com os reparos (a)–(d) incorporados. **Veredito final sobre C: PASS NO ESCOPO, mantido.**

## O que foi e não foi executado

**Executado:** conferência de custódia (hash, CRC, manifesto, identidade byte a byte dos originais); leitura da fita e dos três logs; revalidação de referências de linha nas cópias já verificadas; reanálise dos seis pontos com as fontes. **Não executado:** Lean, Git, rede, nova auditoria, reexecução das sondas da coordenação; nenhuma alteração em C ou nos originais.

**HARD STOP em C.** Sem alteração de projeto ou originais, sem commit, branch, push, PR, CI remoto, tag, Release, DOI, depósito, repasse ou Pedra 71.
