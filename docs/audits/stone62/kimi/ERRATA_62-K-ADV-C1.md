# ERRATA 62-K-ADV-C1 — Revisão pontual do parecer da Pedra 62

**Parecer corrigido:** `RELATORIO_62-K-ADV.md`, 31.667 bytes, SHA-256 `7f2e5e0d34b477154bd6e61bd52e8f012df0a3d03efc80b0b047d1e10a6243b8` (intacto; conferido byte a byte contra a cópia incluída no pacote C1, manifesto OK).
**Candidato:** `c262bfc335b157b3318ef1764905b427bedb8d54` (pai único `ecc2e892f86ee37575785ac92c654ff510534381` = zenodo-v61).
**Data desta errata:** 2026-12-14, 17:06 UTC (2026-12-15, 01:06 UTC+8, horário local da sandbox; 2026-12-14, 14:06 UTC−3, São Paulo).
**Modalidade:** segunda leitura documental, apenas dos pontos da FITA 62-K-ADV-C1. **Sem execução Lean** (como no parecer original): todos os argumentos novos abaixo são estabelecidos **por leitura, no papel**, e nada aqui é atribuído ao kernel. A primeira passagem está preservada; o candidato, o pacote e a base não foram alterados. Nenhuma auditoria nova, nenhuma compilação, integração ou publicação.
**Custódia desta remessa:** `MANIFESTO_SHA256.txt` do pacote C1 conferiu em todos os 19 itens; os 15 fontes são byte-idênticos aos da primeira remessa (os três módulos do candidato com os mesmos SHA-256 do parecer original); `REFERENCIA/` documenta o pacote anterior, não esta entrega, e foi usada só para a conferência do ponto §1.1.

Juízo próprio sobre cada ponto, após verificação independente pelos fontes: **confirmo os três pontos de alcance matemático e as três precisões curtas, sem contestação.** Detalhes e substituições abaixo. Impacto no veredito: **nenhum — PASS NO ESCOPO mantido.**

---

## 1. Ponto 1 (§3.3 do parecer) — "nenhuma refutação seria possível" em N = 1: CONFIRMADO, com substituição

A frase do parecer estava ampla demais. Ela é correta **delimitada ao quadrado elementar** — e falsa se lida como "nenhuma refutação de qualquer forma".

**O que vale para o quadrado em N = 1 (argumento do parecer, mantido):** em `Fin 1`, `shift x dir1 = x`; a holonomia do quadrado colapsa em `U(x,0)·U(x,1)·(U(x,0))⁻¹·(U(x,1))⁻¹ = 1` (grupo comutativo), o loop vira a constante `signChar 1 = 1`, com variância 0. O quadrado, portanto, não pode refutar o predicado em N = 1 — e é por isso que a cadeia formal do candidato exige `2 ≤ N` (SignWitness.lean l.160–169, 174, 202, 219, 231). Correto e mantido.

**O que também vale, no papel, e o parecer omitiu:** no toro de um sítio, com `signLaw`, `β = 0` e `signChar`, o caminho de um único passo `p = [(dir0, true)]` já é fechado — `pathEnd x p = shift x dir0 = x` (WilsonLoop.lean l.34–37; em `Fin 1` o shift é a identidade) — e é permitido pelo predicado, que quantifica sobre **todo** `p : List Step` sem exigir fechamento (Translation.lean l.177–185). A holonomia é `U (x, dir0) * 1 = U (x, dir0)` (WilsonLoop.lean l.44–46): o observável lê uma única ligação de sinal uniforme. Média 0 (ímpar sob o flip dessa ligação, SignWitness.lean l.107–108 e 149–154 — a seção Flip nem usa `NeZero N`, l.103–104); segundo momento 1 (`signChar_mul_self`, l.80–83, e medida de probabilidade); variância 1 > 0. O corolário `not_hasLatticeMassGap_of_variance_pos` (TorusPeriodicity.lean l.194–204) se aplica em N = 1 (as instâncias `NeZero 1` e `Fintype (Site 1)` existem) e refuta o predicado para todo `m` — **por leitura, no papel; não executado em Lean.**

**Distinção registrada:** o enunciado formal do candidato (`not_hasLatticeMassGap_signs`, l.231) usa o quadrado com `2 ≤ N` e nada afirma sobre N = 1 — sem defeito no candidato, em nenhuma direção. O argumento do parágrafo anterior é uma observação da revisão, não um enunciado do módulo.

**Substituição no §3.3:** onde se lê "— **nenhuma refutação seria possível**, e de fato todas as declarações dessa cadeia exigem `2 ≤ N`", leia-se "— **nenhuma refutação pelo quadrado elementar seria possível**, e de fato todas as declarações dessa cadeia exigem `2 ≤ N`. (Registro no papel: o predicado em N = 1 é refutável pelo corolário de variância positiva com o caminho fechado de um passo `[(dir0, true)]` — média 0, variância 1 — mas essa testemunha não é o quadrado e não faz parte do candidato.)"

**Impacto no veredito:** nenhum.

---

## 2. Ponto 2 (§§4.3–4.6, F-1 e veredito) — quem estabelece o quê: CONFIRMADO, com registros

**2.1. O que o módulo estabelece.** `walkBarrierSeparated_sq` (ShiftedSquareSeparation.lean l.333–355) demonstra o parâmetro `n = k − 1` (subtração natural em ℕ; para k = 0, `0 − 1 = 0` e o enunciado é vacuamente verdadeiro). O cabeçalho diz "it is NOT claimed optimal" (l.36): o módulo **não afirma** que `k − 1` é ótimo **nem prova** que não é. Mantido como no parecer.

**2.2. O que a revisão estabeleceu no papel (as duas direções e o domínio).** Para **`1 ≤ k` e `2k ≤ N`**:

- *Direção superior (o ótimo é ≤ k):* o passeio explícito `r_j = ((shift · dir2)^[j] x, dir1, dir2)`, `j = 0 … k−1`, tem comprimento `k − 1` e liga uma plaqueta que toca o primeiro suporte a uma que toca o segundo (consecutivos compartilham o elo `(shift^{j+1} x, dir1)`; `r_0` toca em `(x, dir1)`; `r_{k−1}` toca em `(shift^k x, dir1)`). Qualquer `WalkBarrierSeparated … n` exige `n ≤ length + 1 = k` para esse passeio. Logo nenhum parâmetro acima de `k` vale.
- *Direção inferior (o ótimo é ≥ k):* com os conjuntos de ponta exatos — `c3 p ∈ {c3 x, c3 x − 1}` e `c3 q ∈ {c3 x + k, c3 x + k − 1}`, direto de `c3_of_mem_plaqLinkSet` (l.191) + `c3_of_mem_sq` (l.202), sem lemmas novos — todo passeio tem `length ≥ cd(c3 q − c3 p) ≥ k − 1` (inclusive na meia-volta `2k = N`, onde `cd(k+1) = k − 1`). Logo `k ≤ length + 1` para todo passeio: `WalkBarrierSeparated … k` valeria.
- *Conclusão no papel:* para `1 ≤ k` e `2k ≤ N`, o comprimento mínimo é exatamente `k − 1` e o parâmetro ótimo seria `n = k`. Estabelecido por leitura; **não formalizado na Pedra 62**.

**2.3. O caso k = 0 fica fora do "ótimo n = k"** (registro novo, corrigindo a generalidade do meu §4.6): em k = 0 os suportes coincidem; `n = 1` é automático (`1 ≤ length + 1` sempre) e a caminhada nula em qualquer plaqueta que toca o suporte (por exemplo `sq x`) impede `n > 1` (`2 ≤ 0 + 1` falha). O ótimo em k = 0 é **1**, não `k = 0`. A fórmula "ótimo = k" vale somente no domínio de 2.2.

**2.4. k = 1: "n = 0 fornecido" ≠ "separação máxima zero".** Em k = 1 o módulo fornece `n = k − 1 = 0`, mas a plaqueta `(x, dir1, dir2)` toca ambos os suportes (elos `(x, dir1)` e `(shift x dir2, dir1)`), a caminhada nula limita o máximo a `n ≤ 1`, e pela direção inferior de 2.2 o máximo é exatamente 1. Registro: o parâmetro fornecido (0) não é a separação máxima (1) — coerente com a não-otimalidade declarada.

**2.5. §4.5 — a não implicação não é irrestrita.** Correção de redação: disjunção não implica separação positiva (os quadrados de k = 1 são disjuntos com máximo n = 1 — disjunção por si só não compra `n ≥ 2`); **mas** separação com `n ≥ 2` implica disjunção: um elo comum `ℓ ∈ s ∩ s'` daria uma plaqueta contendo `ℓ` (por exemplo `(ℓ.1, ℓ.2, ν)`, cujo `plaqLinkSet` tem `ℓ` como primeiro elemento, PlaquetteConnectivity.lean l.40–43) tocando ambos os conjuntos, e a caminhada nula forçaria `n ≤ 1`. Onde o parecer diz "os dois conceitos não se implicam", leia-se "disjunção não implica separação; separação com `n ≥ 2` implica disjunção — as hipóteses `hss'` e `hsep` da v50 são de fato independentes **nesta aplicação**, onde a separação fornecida é `n = k − 1` e ambas são demonstradas pelo módulo". (Nota: para `k ≥ 3`, a hipótese `hss'` seria até dispensável — `hsep` com `n = k − 1 ≥ 2` já a implicaria; para `k = 2`, `n = 1` não implica disjunção; para `k = 1`, `n = 0` é vacuosa. A prova independente das duas cobre todos os casos.)

**2.6. F-1 reformulada na chave da fita:** o ganho potencial de afiar `n` de `k − 1` para `k` diz respeito **ao lado direito da cota** — `3·e^{48/113}·e^{−(k−1)/2}` passaria a `3·e^{48/113}·e^{−k/2}`, um fator `e^{−1/2}` na constante — e **não** é uma taxa nova (a taxa segue 1/2 por unidade do parâmetro de separação) **nem** qualquer afirmação sobre a otimalidade da correlação. Segue sugestão futura, sem pedido de refatoração.

**Impacto no veredito:** nenhum. O veredito já registrava a folga como não-defeito com a não-otimalidade declarada pelo módulo; os registros acima apenas delimitam quem prova o quê.

---

## 3. Ponto 3 (§5.4 do parecer) — a volta inteira e o limite: CONFIRMADO, com substituições

**3.1. "O predicado morre em k = 0" — retificação.** O valor `c(0) = 1`, sozinho, **satisfaz** a desigualdade em k = 0 com qualquer `Cc ≥ 1` (`|c(0)| = 1 ≤ Cc·e^{−m·0} = Cc`). Não há contradição em k = 0 isoladamente. A contradição para `m > 0` vem da **repetição nas voltas inteiras**: `c(jN) = c(0) = 1` pela periodicidade (`truncatedCorrelation_translate_periodic`, TorusPeriodicity.lean l.135–143, com `k = 0`), enquanto a cota exige `1 ≤ Cc·e^{−m·jN}` com o **mesmo** `Cc` para todo `j` — impossível quando `j → ∞`. Na cadeia formal, o corolário extrai a contradição **em** k = 0 (o lado direito do iff diz `c(k) = 0` para todo k, instanciado em 0 contra `c(0) = 1`), mas a força que colapsa o predicado é a das voltas inteiras. **Substituição no §5.4:** onde se lê "o predicado morre em `k = 0`, fora do alcance de G4", leia-se "o predicado morre nas voltas inteiras `k = jN`: o valor `c(0) = 1` se repete por periodicidade e a cota com `Cc` uniforme em `k` não acompanha; o corolário formal extrai a contradição em `k = 0`, ponto fora do alcance de G4".

**3.2. "Impossíveis de controlar" para k > N/2 — excessivo; retificação.** Para `N/2 < k < N`, o par é controlado **pela distância cíclica**, aplicando G4 a partir da segunda face: com `x' = sqShift x k` e passo `k' = N − k` (que satisfaz `1 ≤ k'` e `2k' ≤ N` ⟺ `2k ≥ N`), G4 em `x'` limita o par (loop em `x'`, loop em `shift^[k'] x'`); por `wilsonLoop_sqLoop_translate_iterate` (l.153–159) e `shift_iterate_self` (TorusPeriodicity.lean l.95–101), `shift^[k'] x' = shift^[N] x = x`, e pela simetria da covariância (`⟨fg⟩ − ⟨f⟩⟨g⟩` é simétrica em `f, g` por comutatividade do produto em ℝ — identidade definicional), conclui-se no papel:

`|corr(x, x', k)| ≤ 3·e^{48/113}·e^{−(N−k−1)/2}`, para `N/2 < k < N`.

Ou seja: **controle pela distância cíclica** `min(k, N − k)` (com a mesma perda de uma unidade do parâmetro), **não** decaimento para todo `k` sem redução, e **não** uma extensão já formalizada na Pedra 62 — o módulo declara G4 apenas para `2k ≤ N`, e este parágrafo é argumento da revisão, por leitura. **Substituição no §5.4:** onde se lê "e `k > N/2` — impossíveis de controlar por causa da periodicidade", leia-se "e `k > N/2` — fora do alcance direto de G4; no papel, a faixa `N/2 < k < N` é controlável pela distância cíclica via G4 aplicada à segunda face com passo `N − k` e simetria da covariância (não formalizado na 62); `k = N` permanece fora de qualquer controle por esta via, pois os suportes voltam a coincidir".

**3.3. Os três regimes, distinguidos (já parcialmente no parecer; agora explícitos):**
- *k fixo, N crescente:* a cota `3·e^{48/113}·e^{−(k−1)/2}` é constante em `N` — uniforme, mas **não** tende a zero; a estimativa sozinha não dá convergência. (Mantido do parecer.)
- *k crescente dentro de `2k ≤ N`:* o lado direito tende a zero (`e^{−(k−1)/2} → 0`); exige `N → ∞` ao menos tão rápido quanto `2k`, e em volume finito a faixa termina na meia-volta.
- *k = N:* fora da faixa — retorno periódico (`c(N) = c(0)`), sem decaimento possível em geral (no modelo de sinais, `c(N) = 1`).

**Impacto no veredito:** nenhum. As retificações refinam a explicação do mecanismo e o mapa de alcance de G4; não tocam nenhum enunciado do candidato nem a coerência entre os três módulos.

---

## 4. Precisões curtas: CONFIRMADAS

**4.1. §1.1 — os arquivos `.blob`.** Confirmado pela lista de entradas do pacote original (`REFERENCIA/ENTRADAS_ORIGINAIS_62-K-ADV.txt`, 0 ocorrências de ".blob") e por nova listagem direta do ZIP original: **o pacote não continha arquivos `.blob`**. Os três `TorusPeriodicity.blob`, `ShiftedSquareSeparation.blob`, `SignWitness.blob` eram **cópias locais temporárias** criadas na minha área de trabalho durante a custódia. Os três `.lean` efetivamente comparados aos objetos Git são `FONTES/Phase3/LatticeGauge/TorusPeriodicity.lean` (SHA-256 `0d2c7347…1217`, blob `9914283660a6504f6f08d5ed72a9be436858ed02`), `…/ShiftedSquareSeparation.lean` (`a312bc2b…7cff`, blob `5ef6516c93eae89b2c1ffae868c877b9b3c24fa4`) e `…/SignWitness.lean` (`502a61f9…1d91`, blob `6b04549cf416719a7c7f4c99c3b533b010143991`) — os mesmos IDs do parecer, agora também confirmados pelo manifesto do pacote C1. **Substituição no §1.1:** onde se lê "Os três arquivos `.blob` do pacote são byte-idênticos aos blobs Git do candidato", leia-se "Cópias locais temporárias `.blob` (criadas na área de trabalho, não constantes do pacote) e os três `.lean` de FONTES são byte-idênticos aos blobs Git do candidato". Nenhum ID conferido é alterado.

**4.2. §2.2 — uniformidade, não unicidade; e a trivialização sem hipóteses.** Duas correções de precisão: (i) onde o parecer diz "`Cc` … é único para todos os `k`", leia-se "**um mesmo** `Cc` serve para todos os `k`" — o quantificador existencial não exige unicidade (qualquer `Cc' ≥ Cc` também serviria); a força usada na prova forward é a uniformidade em `k`, não a unicidade. (ii) O exemplo de trivialização pela cota a priori `2C²` repousa sobre hipóteses adicionais de `abs_truncatedCorrelation_le` (Translation.lean l.141–146: χ mensurável com `χ ≤ 1`, bound uniforme da ação, mensurabilidade dos observáveis, `0 ≤ β`). Para ilustrar o erro de trocar os quantificadores **sem hipótese alguma**, basta a testemunha pontual `Cc(k) = |c(k)|·e^{mk}`: com `Cc` dependendo de `k`, a desigualdade `|c(k)| ≤ Cc(k)·e^{−mk}` vira igualdade para quaisquer observáveis e qualquer `m > 0` — o predicado trocado é vacuamente verdadeiro. Mantida a conclusão do parecer (a ordem publicada é a que tem conteúdo, e o candidato a usa fielmente).

**4.3. §5.2 e F-3 — D = 8 exato na faixa; nome qualificado do lema de β = 0.** (i) Na faixa de G4 (`1 ≤ k`, `2k ≤ N`) tem-se `N ≥ 2`, e com `N ≥ 2` os quatro elos de cada quadrado são **distintos** (duas distinções por direção; duas por `shift x dir1 ≠ x` e `shift x dir0 ≠ x`, que valem para `N ≥ 2`): logo `|s| = |s'| = 4` e a etapa `D ≤ 8` da versão uniforme (l.423–426) **não perde nada** na faixa — a constante `e^{48/113}` é exata ali. A observação F-2 (card = 2 em N = 1) permanece verdadeira e inteiramente fora da faixa de G4. (ii) F-3: o lema geral de β = 0 é `LatticeGauge.gibbsExpectation_zero`, no arquivo `Beta0.lean` (l.40–46); o reuso no lugar de `SignWitness.gibbsExpectation_zero_eq` (l.195–198) permanece **sugestão**, sem pedido de refatoração.

---

## 5. Síntese de impacto e limites

| ponto | natureza | onde | impacto no veredito |
|---|---|---|---|
| 1 — N = 1 | imprecisão do parecer (delimitação) | §3.3 | nenhum |
| 2 — otimalidade/domínio | registro de domínio e direções | §§4.3–4.6, F-1 | nenhum |
| 3 — mecanismo e alcance | imprecisão do parecer (retificação) | §5.4 | nenhum |
| §1.1 — `.blob` | registro de custódia (cópias locais) | §1.1 | nenhum |
| §2.2 — redação/quantificador | precisão | §2.2 | nenhum |
| §5.2, F-3 — exatidão/nome | precisão | §5.2, F-3 | nenhum |

Nenhuma das correções toca enunciados do candidato, a custódia dos objetos Git, ou qualquer conclusão dos quatro eixos. **Veredito mantido: PASS NO ESCOPO para `c262bfc335b157b3318ef1764905b427bedb8d54`.**

**Limites desta errata:** segunda leitura documental restrita aos pontos da FITA 62-K-ADV-C1; **sem execução Lean** — os argumentos novos (testemunha de um passo em N = 1; otimalidade `n = k` nas duas direções; controle cíclico para `N/2 < k < N`) são estabelecidos por leitura, no papel, e não constituem enunciados formais novos nem modificação do candidato. Parecer original, candidato, pacotes e base permanecem intactos.

HARD STOP.
