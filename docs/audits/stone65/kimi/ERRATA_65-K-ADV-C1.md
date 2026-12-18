# ERRATA 65-K-ADV-C1 — Precisões ao parecer adversarial da Pedra 65

**Documento retificado:** `RELATORIO_65-K-ADV.md` (36.446 bytes; SHA-256 `3778adbb0f2e2721c6e0dff8ad18bfeda42a4dd7518c0d90523aad9d1cd919ef`), **preservado byte a byte** — esta errata é documento separado; o parecer original não foi editado.
**Fita ativa:** `00_FITA_65-K-ADV-C1.md` (pacote `PEDRA65_PARA_KIMI_C1.zip`, SHA-256 `9c7ceb0941653fc91ed09df19dfaac3de5998f90463902a81565a75b832f421f`). Seis pontos de coordenação.
**Alvo congelado:** C = `7beefe015f4cec81b0cb653385d5e12acacb77be`, pai único X = `465911cca8bee600cb3a301a08a70068d2f22e0a`.
**Data desta errata:** 2026-12-18, carimbos em **UTC+8** (fuso do sandbox, verificado por `date` no momento da escrita: 18/12, UTC+8). **Modelo:** Kimi K3 (Moonshot AI) — única versão que me é conhecida.
**Modalidade:** leitura dirigida; **sem execução Lean** e sem novos testes; sem consulta a outro parecer. A leitura da coordenação não é execução; onde confirmo, confirmo contra os fontes byte-verificados.

## 0. Custódia do pacote C1 (todas as verificações passaram)

1. **CRC:** `unzip -t` sem erros. **Manifesto da raiz:** 9/9 itens OK; cobertura exata (10 arquivos = 9 listados + o próprio manifesto).
2. **Identidades:** `ORIGINAL/RELATORIO_65-K-ADV.md` = SHA-256 `3778adbb…` (byte-idêntico ao entregue); `ORIGINAL/PEDRA65_PARA_KIMI.zip` = `62097e76…` (o pacote original da pedra); `ORIGINAL/ERRATA_64-K-ADV-C1.md` = `ee9bee23…` (minha errata anterior, referência). Os cinco textos de `FONTES/*.txt` são byte-idênticos aos módulos do candidato C (checkout reconstruído do ZIP de custódia, mesma rota manual da revisão: `index-pack` → shallow em X → `bundle unbundle` → `checkout --detach C`).
3. Sem divergência de objeto; nenhuma parada por identidade foi acionada.

## 1. Ponto 1 — §4 e §5: direções e premissas (CONFIRMO E RETIFICO)

**1a. A direção da inversa (§4 do parecer).** Frase original: *"usa-se a seção (direção `proj ∘ fill = id`), nunca uma suposta inversa de `proj`; **`fill` não precisa ser inversa à direita de nada**"* (l. 52). A última cláusula está **errada**. Referência: `proj_fill` (módulo I, l. 122) — `proj s (fill s x) = x`, ou seja `proj s ∘ fill s = id`. Disso segue justamente que **`fill s` é inversa à direita de `proj s`** (equivalentemente, `proj s` é inversa à esquerda de `fill s`) — é o conteúdo de "seção". **Ajuste confirmado:** a formulação correta é — `fill s` é inversa à direita de `proj s`; a composição oposta (`fill s ∘ proj s = id`) **não** é exigida nem vale em geral; nenhuma inversa na direção errada é usada na seleção da base (que é a pré-imagem pela seção). Efeito no veredito: nenhum (imprecisão de redação minha sobre terminologia de inversas; a verificação do argumento — que não há inversão ilegítima — permanece).

**1b. "Cover is not assumed anywhere" (§5 do parecer).** Referência: cabeçalho do módulo II, l. 31–33, e os enunciados. A precisão pedida: `Cover` **não é premissa global** da construção — `q`, `mstar` e `lam` são definidos para todo `Regime` sem `Cover` — **nem hipótese da prova de `cover_of_code`** (que a demonstra); **cinco lemas recebem `hC`**: `one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`, `isProjectiveLimit_lam` — exatamente os cinco que o meu §5 enumerou. Isso é uso local de hipótese, distinto de premissa global e distinto de circularidade (que descartei e mantenho descartada: nada em II assume `Cover` para provar `Cover`). **Sem alteração de conteúdo no meu parecer; registro a leitura precisa da frase do cabeçalho.**

**1c. Perda de massa (§5).** Confirmo o que o parecer disse e o que ele não disse: `lam_le_w` dá só `≤`; **nenhuma perda efetiva de massa foi exibida** por mim nem pelo candidato — a estimativa `lam univ ≤ 1` sozinha não exibe perda. A única afirmação honesta, e a que fiz, é de possibilidade: sem `Cover`, o argumento do complemento em `lam_loc` não fecha. Mantido, com esta redação.

## 2. Ponto 2 — §6: custos e sobreposições (CONFIRMO E RETIFICO)

**2a. Custos zero.** Frase original: *"Custos zero: excluídos porque `δ n > 0` em todo n"* (l. 95). Imprecisa: conflui a margem auxiliar com os pesos. **Ajuste confirmado:** o erro auxiliar `δ n` é **estritamente positivo** (a ampliação `exists_isOpen_lt_add` exige margem ≠ 0); já o **peso `w (A n)` pode ser zero** — inclusive com `A n = ∅`. Refeito o caso: se `w (A n) = 0` (base vazia ou evento de peso nulo), a regularidade externa entrega um aberto `O n` com `ρ (O n) < 0 + δ n = δ n` — a conta `h2`–`h6` não muda, porque usa `ρ (O n) ≤ w (A n) + δ n`. Nada é excluído; o caso funciona. Efeito no veredito: nenhum.

**2b. Sobreposições.** O que o parecer disse permanece, com a separação pedida: o **argumento de cobertura** não requer disjunção dos `A n` — a subaditividade finita D0 (`w_biUnion_le`) vale para uniões arbitrárias e a ampliação não precisa preservar disjunção. Distinto disso, a **aditividade disjunta** é usada **dentro de lemas auxiliares**: a prova de `w_union_le` decompõe `A ∪ B = A ∪ (B∖A)` e aplica `w_union_disjoint'`; e `w_iUnion_same` (módulo I) vem do `hasSum_P_iUnion` da 64, que é por família disjunta numa janela comum. Duas afirmações diferentes; ambas verificadas nos fontes.

**2c. O teste pedido, completado: um código concreto de imagem própria.** G = {−1, +1} multiplicativo, σ-álgebra discreta (boreliana padrão). Código: `b(+1) = (true, true, …)`, `b(−1) = (false, false, …)` (sequências constantes); `r y = if y 0 = true then +1 else −1` (**retorno pelo primeiro bit**). Verificação: `r (b g) = g` para os dois pontos (a inversa à esquerda exigida por `Code.left`); `b` é mensurável (domínio discreto) e `r` é mensurável (`r ⁻¹' {+1} = {y : y 0 = true}` é um cilindro de `Bits`). **Imagem própria:** `range b` = {as duas constantes} ⊊ `Bits` — a sequência alternada `y* = (true, false, true, false, …)` está **fora da imagem**. **Comportamento fora da imagem:** `r y* = +1` (primeiro bit); `b (r y*) = const true ≠ y*` — confirma que `b ∘ r = id` não vale nem é exigida. **A configuração coberta:** `decAll` da configuração constante `y*` é a configuração toda `+1` de Ω G — configuração honesta, à qual a hipótese de cobertura `hcov` se aplica; o evento que a cobre puxa de volta um cilindro aberto de códigos que contém `y*`. É exatamente o mecanismo do passo 4 da minha reconstrução (parecer §6): quem é coberto é o **decodificado**. E o papel da regularidade é no **espaço de códigos de cada janela** (`Win Bits s`, produto finito de compacto metrizável), onde vive `ρ` — nunca em Ω G.

## 3. Ponto 3 — §6.4: o desafio (CONFIRMO E RETIFICO)

**3a. A instância na convenção de Lean.** Onde escrevi "G = ℤ (…, grupo)", a instância pertinente na convenção multiplicativa da biblioteca é **`Multiplicative ℤ`** com a estrutura mensurável discreta (enumerável, boreliana padrão). A matemática do exemplo é a mesma; a menção à instância é que devia ter essa forma. Retificado.

**3b. Abertos e fechados — duas topologias distintas.** Frase original: *"mesmo num compacto, os eventos A n não são abertos na topologia relevante"* (l. 105). **Errada como afirmada.** A precisão correta tem duas metades: (i) na **topologia produto dos fatores discretos** de Ω G, os cilindros de um elo `{U(ℓ₀) = n}` são **abertos e fechados** (pré-imagem de um ponto por uma projeção contínua, pontos abertos na discreta) — a obstrução ao argumento apressado **não** é falta de abertura: é que Ω (Multiplicative ℤ) **não é compacto**, e portanto cobertura aberta não força subcobertura finita; (ii) no **compacto de códigos**, os conjuntos decodificados `decW ⁻¹' base` são **mensuráveis, e mensurável não implica aberto** — a abertura lá vem da ampliação `O n`, não dos eventos originais. Não afirmo que nenhuma delas é aberta; retifico a frase.

**3c. A soma da partição: exatamente 1, sem "folga".** Frase original: *"satisfaz `Cover` com folga"* (l. 105). **Errada.** A família {A n} é uma **partição de uma única janela** ({ℓ₀}): todos os A n são locais nessa mesma janela e disjuntos, com união = univ. Pelo módulo I (`w_iUnion_same`, sob regime), `∑' n, w (A n) = w (⋃ n, A n) = w univ = 1` — **exatamente 1**: a desigualdade de cobertura é **saturada**, não satisfeita com folga. E não preciso de independência nem de medida global nessa conta — a marginal `ν {ℓ₀}` já é probabilidade pelo módulo I. (Meu parêntese "no modelo produto independente…" era desnecessário e sai.) O exemplo **refuta a inferência direta** de subcobertura finita dos originais — e só isso: **não** prova `Cover` para todas as famílias, e **não** estabelece que a ampliação aberta seja a única prova possível. A rota efetiva do candidato (ampliar no compacto de códigos, extrair a subcobertura dos ampliados, pagar com δ) permanece descrita como está — sem reivindicação de exclusividade. Efeito no veredito: nenhum.

## 4. Ponto 4 — §7, O3 e §9: definição ≠ teoremas; hipóteses não intercambiáveis; a linha sem Regime (CONFIRMO E RETIFICO)

**4a. `muInf` é definição, não teorema de existência.** Frase original (O3, l. 169): *"Os teoremas fortes de existência (`muInf`, `existsUnique_measure`) pedem `[StandardBorelSpace G]`…"*. Imprecisa em dois pontos. (i) `muInf μm hR := lam μm hR` (IV, l. 106) é uma **definição**: o parâmetro de regime `hR` está presente na assinatura (via `lam`), mas a definição **não usa** a instância `[StandardBorelSpace G]` nem código algum — quem usa é o *teorema sobre* a definição (`hasLocalLaw_muInf`, via `cover_of_standardBorel`). (ii) As hipóteses dos quatro teoremas **não são intercambiáveis**:

| Teorema | Hipóteses |
|---|---|
| `HasLocalLaw.unique` (l. 74) | `hR : Regime` apenas — unicidade **condicional**, sem existência, sem código, sem Borel |
| `existsUnique_of_code` (l. 88) | `hR` + `c : Code G` — sem standard Borel |
| `existsUnique_measure` (l. 129) | `hR` + `[StandardBorelSpace G]` |
| `eq_muInf_of_hasLocalLaw` (l. 137) | `hR` + `[StandardBorelSpace G]` (está na `section Infinite`, que a carrega) |

Retifico O3 nesses termos; a tabela do meu §7 já separava "Code" de "StandardBorel" corretamente e permanece.

**4b. A linha sem Regime (pedida na fita original da 65, eixo 4 — aqui entregue).** Sem `Regime`, com as instâncias estruturais apenas: pode-se **definir** `Loc` e seus fechamentos (módulo II, `section Loc`, só `MeasurableSpace G`), `fill`/`base`/cilindros (módulo I, `One`/`Group` + mensurabilidade), `w` e `q` (funções totais — valores sem controle), `HasLocalLaw` e `Code`; e pode-se **transportar estruturalmente**: `HasLocalLaw.eq_w` (sem instância alguma — desdobramento), `ind_preimage_T`, `isLocalEvent_preimage_T`, `measurable_T` e `P_preimage_T` (via `ω_Tf` — igualdade de sequências, instâncias estruturais apenas, conforme a contabilidade da errata 64-C1). O que **já não** se faz sem Regime: `mstar` e `lam` tomam `hR` porque `q_empty` precisa de `w_empty` ← `P_empty`, que pede `hβ, mχ, hχabs` (sem `hsmall`); e nada de existência, normalização (`lam_univ`) ou representação é promovido sem `Cover`/código/Borel. Nenhuma hipótese suficiente é aqui declarada necessária.

**4c. Preservação da lei ≠ igualdade das medidas (§9, confirmado e afiado).** `HasLocalLaw.map_T` diz que o push-forward **preserva a lei local** (propriedade); `muInf_map_T` diz que as medidas são **iguais** — e só se obtém pela unicidade (`eq_muInf_of_hasLocalLaw`). Meu §9 já as separava ("Separação pedida"); registro a formulação da coordenação como a precisa. Efeito no veredito: nenhum.

## 5. Ponto 5 — §8 e §10: a família e os números; o alcance de `integral_ind`; nomes (CONFIRMO E RETIFICO)

**5a. Aplicação à minha família vs formalização no candidato.** O que o candidato prova e se aplica à minha família do primeiro sucesso: `HasLocalLaw.measure_iUnion_local` — a igualdade com **μ à esquerda**, `μ (⋃ Bₙ) = ∑' ofReal (P (Bₙ))`, válida porque cada `Bₙ` é local e a família é disjunta (e, no modelo de sinais, μ = `muInf` serve: grupo finito ⇒ discreto ⇒ standard Borel). O que o candidato **não** formaliza: os **valores numéricos** `P (Bₙ) = 2^{−(n+1)}` e a **independência** dos elos a β = 0 usada para calculá-los — ambos são conta **minha, externa**, da revisão da 64, não enunciados nem provados nos cinco módulos. A frase do meu §8 ("o meu cálculo externo da 64 previu os valores certos; a pedra os torna teorema") é precisa **somente** quanto à forma da igualdade; os números continuam externos. Retifico a nuance.

**5b. Alcance de `integral_ind` (V, l. 230–233).** O lema isolado **não pede finitude** de μ: `∫ U, ind A U ∂μ = (μ A).toReal` para qualquer medida — correto porque, se `μ A = ⊤`, os dois lados se anulam (integral de Bochner de não-integrável é 0; `toReal ⊤ = 0`). Seu **uso** em `integral_stepF` (l. 242–246) está sob probabilidade (`HasLocalLaw.isProbabilityMeasure`) e com integrabilidade estabelecida à parte (`integrable_ind`, que **esse sim** pede `[IsFiniteMeasure μ]`, para o `integral_finset_sum`). As duas afirmações são compatíveis e estavam refletidas no parecer; registro a distinção explicitamente.

**5c. Identidades de ω sem regime vs valor como limite.** No módulo V: `ω_congr` (usado nas l. 185 e 200) é identidade de sequências, sem regime — e é tudo o que aqueles passos precisam; `ω_finset_sum`, `ω_stepF` e `abs_ω_sub_ω_stepF_le` tomam `hR` e usam o **valor** de ω (limite), como deve ser. A disciplina permanece a da 64 (e da errata 64-C1). **Nomes de lemas citados no meu §10:** conferidos um a um contra os fontes — `integral_finset_sum`, `integral_mul_left`, `integral_sub`, `integral_ind`, `integrable_const` (`.indicator`), `Memℒp.of_bound`, `norm_integral_le_of_norm_le_const`, `measure_univ`, `ENNReal.one_toReal`, `ω_finset_sum`, `ω_smul`, `abs_ω_le`, `isLocal_sub_stepF`, `integral_stepF_eq_ω`, `integral_muInf`, `ω_fZ_corr`, `IsLocal.mul` — todos com esses nomes e nos usos citados (linhas na minha revisão; os nomes Mathlib permanecem sob a ressalva de confiança de compilação do §11/O1 do parecer).

Efeito no veredito: nenhum.

## 6. Ponto 6 — Proveniência: a data do cabeçalho (CONFIRMO E RETIFICO)

**Fato:** o cabeçalho do parecer diz "Data da revisão: 2026-12-17. Carimbos em UTC+8". **Evidência (não inferida do Git):** o arquivo entregue tem carimbo de escrita **2026-12-18 07:11:46 +0800** (sistema de arquivos do sandbox), ou seja, **2026-12-17 23:11:46 UTC**; o fuso do sandbox é UTC+8 (verificado agora por `date`). O timestamp de C (17/12 20:49:02 UTC = 18/12 04:49:02 UTC+8) **precede** a emissão — ordem consistente. **Conclusão:** a data "2026-12-17" do cabeçalho é correta **em UTC** (23:11 do dia 17), mas o cabeçalho declarava UTC+8, fuso em que a emissão já era **18/12**. O par escrito estava inconsistente; a forma precisa é **2026-12-18 (UTC+8) = 2026-12-17 23:11 UTC**. A data era, portanto, nominal/local-malcombinada — não havia intenção nem efeito sobre conteúdo. (Para registro: o parecer da 64, escrito 17/12 02:40 UTC+8, tinha o par consistente; só a 65 cruzou a meia-noite.) **Não é divergência de SHA** — todos os hashes conferem (§0). A linha 435 corrigida na v64 confere, como a coordenação registra — é o fato de continuidade do meu §1.6.

## 7. Síntese e veredito

| Ponto | Objeto no parecer | Decisão | Efeito no veredito |
|---|---|---|---|
| 1 | §4 (inversa à direita), §5 (premissa vs hipótese; perda efetiva não exibida) | Confirmo e retifico a terminologia; preciso a leitura do cabeçalho II | Nenhum |
| 2 | §6 (custos zero; sobreposição; código concreto de imagem própria) | Confirmo e retifico; teste completado (sinais, sequências constantes, retorno pelo 1º bit) | Nenhum |
| 3 | §6.4 (instância multiplicativa; clopen vs não-compacto; saturação; sem exclusividade de rota) | Confirmo e retifico as três frases | Nenhum |
| 4 | O3 (`muInf` é definição), §7 (hipóteses não intercambiáveis), §9 (preservação ≠ igualdade); linha sem Regime entregue | Confirmo e retifico | Nenhum |
| 5 | §8 (números externos ≠ formalizados), §10 (alcance de `integral_ind`; nomes conferidos) | Confirmo e retifico | Nenhum |
| 6 | Cabeçalho (data nominal/local-malcombinada) | Confirmo e retifico: 2026-12-18 (UTC+8) = 2026-12-17 23:11 UTC | Nenhum |

Os seis pontos são precisões ao **meu parecer** (terminologia de inversas, separação de premissas, dois casos de borda, topologia do exemplo, escopo de teoremas, data); nenhum identifica defeito em C. Nenhuma objeção de mérito ao candidato surgiu nesta rodada.

**Veredito global sobre C: MANTIDO — PASS NO ESCOPO** para `7beefe015f4cec81b0cb653385d5e12acacb77be` (pai único `465911cca8bee600cb3a301a08a70068d2f22e0a`).

**Limitações desta errata:** sem execução Lean e sem novos testes; linhas e enunciados relidos nos fontes byte-verificados do pacote; a evidência de data é o carimbo de escrita do arquivo entregue e o `date` do sandbox — não inferi hora real da revisão a partir do Git; versão do modelo declarada conforme conhecida (Kimi K3); nenhuma prova "perdida" foi suposta. Originais (parecer da 65, errata da 64, pacotes) preservados byte a byte.

Bytes e SHA-256 desta errata registrados fora do arquivo, na mensagem de entrega.

**HARD STOP** — sem editar o candidato, sem commit, remoto, push, PR, CI, tag, Release, depósito, comunicação com outro revisor ou Pedra 66. Só Ju recebe o retorno.
