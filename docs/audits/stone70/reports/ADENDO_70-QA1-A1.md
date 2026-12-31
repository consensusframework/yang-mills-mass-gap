# ADENDO 70-QA1-A1 — precisões do relato e controles externos

**Papel:** auditor Lean (QA1), a mesma instância que emitiu o relatório 70-QA1 · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` (não verifico além dessa declaração) · **Data UTC:** 2026-12-30 · **Alvo:** C = `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9`, pai único S69 = `121378ea4a976be432efdc514d3e304ac1da7203`, árvore `2606bb3a0fec541cd77f3197f5800e15778f9ad1`.

Este adendo não edita o relatório, as matrizes nem a evidência da 70-QA1. Onde digo "redação substitutiva", o texto vale como errata lida ao lado do original. "Relatório" é `RELATORIO_70-QA1.md`; `E/` é o conteúdo de `QA1_70_evidence.zip`; `A1/` é o conteúdo de `QA1_70_A1_evidence.zip`.

## Resumo

**O veredito não muda: PASS NO ESCOPO**, global e nos oito eixos. **A conclusão sobre C não muda.** Não encontrei defeito de mérito nem de identidade.

Verifiquei os quatro itens contra as fontes e aceito todos. São imprecisões do meu relato. Vários trechos do relatório ganham redação substitutiva, e a matriz de declarações tem uma correção real: em **duas** das 112 linhas o critério "corpo usado" estava exagerado.

As três sondas pedidas compilaram:

- o operador nilpotente num espaço de Hilbert de verdade, com o mesmo espaço e o mesmo operador nas duas refutações;
- a cota |cov|ⁿ ≤ ‖…‖ ≤ qⁿ especializada à medida da Versão 65, para todo β do regime e n ≥ 1;
- e, por minha conta, o confronto de **tipos** das 31 rederivações: 31 de 31 com tipo definicionalmente igual ao de C, 26 delas idênticas na estrutura.

Nada disso é resultado de C.

## Custódia

Registro em `A1/custody_A1.txt`.

- Transporte: SHA-256 igual ao da sua mensagem; 7 entradas, nomes seguros e únicos, CRC limpo; manifesto 6/6 com cobertura exata.
- `ORIGINAIS/`: os quatro avulsos são idênticos byte a byte aos que entreguei.
- `QA1_70_evidence.zip` em extração nova: manifesto 139/139, três cópias internas idênticas, congelamento 112/112 com o mesmo digest (`c627b1e6…78c6`), sequência com quatro registros em ordem.
- A cópia congelada da minha bancada coincide com a extraída: 0 diferenças.
- `Fita70QA1.zip`: idêntico ao transporte anterior, manifesto 13/13. Nada nele foi executado; o arquivo da segunda passagem não foi reaberto.
- Bancada: C com árvore `2606bb3a…`, estado limpo, sem remoto, 169 oleans do meu build. Os mesmos pins. Sem reconstrução, sem rede.

## 1. Controles "sem simetria": aceito

**O que os controles antigos fazem.** `Q6_no_symmetry` (`E/01_first_pass_frozen/tests/t6_detector.lean`; matriz de testes, linha 162) e `QC_no_symmetry` (`t9_challenge.lean`; matriz, linha 295) usam ℝ × ℝ com a norma do máximo. Esse espaço não tem o produto interno real exigido nos resultados positivos. Logo eles mudam **duas** coisas de uma vez: saem do quadro hilbertiano e não têm simetria. Mostram que a conclusão falha numa classe mais ampla; não isolam a retirada da simetria.

As linhas da matriz já diziam "no inner product structure" e "not an inner product space" na coluna de limites. O relatório, não: as linhas 134 e 170 dizem "Sem simetria: falso", o que lê mais do que o teste dá.

**Redação substitutiva para os controles antigos** (relatório, linhas 134 e 170; leitura das duas linhas da matriz). "Num espaço normado que não é de produto interno (ℝ × ℝ com a norma do máximo), uma aplicação nilpotente viola a conclusão. Esse controle não isola a simetria: falta-lhe também o produto interno."

**O controle que isola**, novo e externo (`A1/src/A1_Euclid.lean`, log `A1/logs/A1_Euclid.log`, rc 0, 0 avisos, só `Mathlib` importado). Espaço: `EuclideanSpace ℝ (Fin 2)`. Operador: N x = x₂ • e₁, linear e contínuo. O mesmo espaço e o mesmo N em tudo.

| Resultado | Enunciado |
|---|---|
| `hilbert` | o espaço é completo e tem produto interno real |
| `N_contraction` | ‖N x‖ ≤ ‖x‖: o resto é mantido |
| `N_e₂`, `N_e₁` | N e₂ = e₁ e N e₁ = 0 |
| `inner_values`, `not_symmetric` | ⟨N e₂, e₁⟩ = 1 e ⟨e₂, N e₁⟩ = 0; N não é simétrico |
| `N_sq_e₂`, `N_e₂_ne_zero` | N² e₂ = 0 e N e₂ ≠ 0 |
| `delayed_collision`, `collision_equivalence_fails` | e₂ e 0 coincidem após dois passos e não após um |
| `strict_failure`, `inequality_fails` | ‖N² e₂‖·‖e₂‖ = 0 < 1 = ‖N e₂‖² |

Dezenove nomes, cada um com tipo impresso e `#print axioms` (o trio). Não é modelo Wilson. Agora sim: num espaço de Hilbert real, com operador linear, contínuo e contrativo, retirar a simetria basta para a colisão atrasar e para a desigualdade do desafio falhar.

## 2. O que foi compilado sobre a medida da Versão 65: aceito

**Antes deste adendo**, o estado exato era:

- `QC_cov_lower` e `QC_cov_frame` (matriz, linhas 304 e 305): para **toda** μ com a lei local, todo β do regime, todo n ≥ 1.
- `QC_on_musign` (linha 307): na medida da Versão 65, **só** |cov| ≤ q β.

A frase do relatório, linha 176, "Compilado também na medida da Versão 65", vinha logo depois da desigualdade em n e sugeria que ela estava especializada ali. Não estava. Valia como consequência imediata de um teorema geral e de `μsign_hasLocalLaw`; consequência não é especialização compilada.

**Agora** (`A1/src/A1_musign.lean`, log `A1/logs/A1_musign.log`, rc 0). O arquivo importa o módulo `t9_challenge`, compilado a partir de cópia **idêntica** da fonte congelada (digest conferido), sem modificá-la.

| Resultado novo | Enunciado |
|---|---|
| `cov_frame_musign` | para 0 ≤ β ≤ 1/40000 e n ≥ 1, na medida da Versão 65: \|cov\|ⁿ ≤ ‖Tⁿ(J Xv) − PH(J Xv)‖ ≤ (q β)ⁿ |
| `cov_pow_le_musign` | idem: \|cov\|ⁿ ≤ (q β)ⁿ |
| `nat_convention` | (0 − 1 : ℕ) = 0 |

Nenhuma hipótese sobre cov; nenhuma positividade afirmada. A cota inferior só informa se cov ≠ 0, o que continua não estabelecido.

**Redação substitutiva** (linha 176). "Usa a identidade de detecção de C (aplicada), ‖J Xv‖ = 1 e a desigualdade acima. Na medida da Versão 65 a primeira passagem compilou apenas |cov| ≤ q β; a forma com n foi especializada depois, no adendo A1."

**Redação substitutiva** (linha 180). "Prova matemática sem execução: nenhuma, **entre os alvos listados nesta seção**: a desigualdade abstrata, as duas especializações em H, os controles n = 0 e sem simetria, e a cota dos sinais para μ geral. O que a seção descreve como consequência e não lista como compilado não foi compilado."

**n = 0** (linha 169). O controle `QC_n0_fails` (matriz, linha 300) escreve o expoente como `0 - 1` nos **naturais**, onde a subtração trunca: 0 − 1 = 0. O enunciado refutado é, portanto, 1 ≤ ‖z‖·1, falso em u = 0. Não é uma afirmação sobre um expoente −1.

## 3. Eixos 6 e 8

### "Mesma projeção" (linha 135): aceito

A última frase, "A distância tende a zero sem que haja igualdade em tempo finito", junta duas coisas.

- **O que PH x = PH y dá sozinho:** convergência, ‖Tⁿx − Tⁿy‖ → 0 (`Q6_same_projection_limit`, matriz, linha 171). Nada sobre distinção.
- **O que falta para "sem igualdade":** que o par seja distinto depois de um passo, T x ≠ T y. Aí, pela equivalência de colisões, ele é distinto em todo passo positivo.

**Redação substitutiva.** "Com PH x = PH y a distância tende a zero. Se além disso T x ≠ T y, não há igualdade em nenhum passo positivo. Um par assim existe se e só se T ≠ PH (`Q6_same_projection`), o que não está estabelecido para nenhum β > 0."

### U(n) (linha 149): aceito

"A ponte de sinais não tem análogo em U(n)" lê como inexistência matemática. O que sei é menor.

**Redação substitutiva.** "Nesta entrega não há uma ponte análoga para U(n): os módulos de C só a enunciam no modelo de sinais, e eu não escrevi nem testei uma. Isso não diz se ela existe."

A linha 239 da matriz ("the sign bridge has no U(n) counterpart") recebe a mesma leitura.

### Nomes ambíguos (linhas 151 e 259): aceito

São **cinco**, registrados em `t8b_names` (matriz, linhas 275, 276, 278, 281 e 289):

| Nome | Interpretações | Origem |
|---|---|---|
| `T` | `S70.T`, `LocalLimit.T` | Pedra 70 |
| `H` | `S70.H`, `Foto.H` | Pedra 70 |
| `J` | `S70.J`, `S68.J` | Pedra 70 |
| `ω` | `S70.ω`, `LocalLimit.ω` | Pedra 70 |
| `P` | `S69.P`, `W66.P`, `LocalLimit.P` | **herdado**, linha 21 do arquivo |

O relatório fala em cinco na abertura do §1 e lista quatro nas linhas 151 e 259. O quinto é `P`, que já era ambíguo antes da Pedra 70. Os quatro da 70 são novos.

### Topologia (linha 96): aceito

"A única topologia encontrada" pode ser lido como unicidade.

**Redação substitutiva.** "Em E, a busca de instâncias seleciona a topologia da norma construída a partir de Bq, e o termo selecionado não contém a topologia produto. A busca devolve uma instância; não prova que seja a única topologia possível naquele tipo."

### O-6 (linha 261): refino e reduzo

A docstring de `T_eq_zero_of_T_T_eq_zero` diz "(symmetry alone)". A prova usa `inner_T` e `inner_self_eq_zero`. Este último é a definitude do produto interno, que faz parte da **estrutura** do espaço de Hilbert H, não de uma hipótese sobre T.

Lida no contexto, a frase é correta: **entre as propriedades de T**, só a simetria é usada; nem a contração nem a taxa entram. A minha observação vale apenas como esclarecimento e deixa de ser ressalva de redação.

**Redação substitutiva de O-6.** "A docstring diz '(symmetry alone)'. No contexto de Hilbert isso é exato quanto a T: a única propriedade de T usada é a simetria. A definitude usada é a do produto interno do próprio espaço."

A sonda de §1 confirma que a simetria não é dispensável nesse mesmo quadro.

## 4. Contagens e critérios

### Conciliação: confere

Lida de `ORIGINAIS/70_QA1_TEST_MATRIX.tsv`, sem regenerar (`A1/reconciliation_counts.txt`).

| Parcela | Linhas |
|---|---:|
| linha de arquivo (`t1_object`) | 1 |
| ocorrências nomeadas | 159 |
| exemplos anônimos | 8 |
| sondas (10 de instância, 117 de cadeia, 20 de `#check`) | 147 |
| **primeira passagem** | **315** |
| segunda passagem | 16 |
| **total** | **331** |

As 159 ocorrências são 148 teoremas e 11 linhas de definição. Os nomes **distintos** são 151: 148 teoremas e 3 definições (`QXv`, `QYv`, `Q2_H_inner`). A diferença de 8 vem de `QXv` e `QYv`, compiladas em cinco arquivos cada.

### "Corpo usado" nas instâncias: aceito, com correção real

Conferi as quatro instâncias contra as fontes congeladas.

- `instNormedAddCommGroupE` e `instInnerProductSpaceE`: o corpo **é** aberto pelos `rfl` congelados. Confirmado.
- `instAddCommGroupE` e `instModuleE`: **não**. Nos testes congelados elas aparecem só como o lado direito de uma igualdade de projeção; o corpo delas (`inferInstanceAs` sobre o quociente da 69) não é aberto ali. O critério "its BODY is used" estava **exagerado** nessas duas linhas (matriz de declarações, linhas 3 e 4).

**Efeito, tal como congelado:** aplicadas 74 → **72**; só o nome 3 → **5**. Nenhuma declaração cai para "só lida".

**Fechado agora**, fora dos congelados (`A1/src/A1_instances.lean`, rc 0): os quatro corpos lidos de volta por `rfl`. Os dois algébricos coincidem com as instâncias do quociente da 69; os dois métricos, com o que as fontes dizem.

### "Só no tipo" em UE, UEL, T: o rótulo estava impreciso

Os rastros congelados mostram `T` em **valores** das minhas provas, não só em tipos. O que é verdade é outra coisa: eu nunca abro o **corpo** dessas três definições; uso o nome e obtenho as propriedades por lemas de C (`T_coe`, `UE_apply`, `UEL_apply`).

**Redação substitutiva** (relatório, linhas 89, 272 e 280; coluna de modalidade nas linhas 24, 27 e 29 da matriz). Onde se lê "só no tipo", ler "**só o nome (corpo não aberto)**".

### "Mesmo enunciado" nas 31 rederivações: precisado por confronto de tipos

O critério congelado dizia "own named proof of the same statement" e apoiava-se numa sonda de **cadeia**. A fita tem razão: sonda de dependência não confronta tipos. A sonda de cadeia prova que a minha demonstração não alcança o alvo; não prova que os enunciados coincidem.

Fiz o confronto agora (`A1/src/A1_types_*.lean`, seis arquivos, um por módulo de teste congelado, compilado de cópia idêntica). Para cada par, dois testes: igualdade **estrutural** dos tipos das duas constantes (a menos de nomes de variáveis ligadas) e igualdade **definicional**.

| Resultado | Pares |
|---|---:|
| tipo estruturalmente idêntico | 26 |
| tipo definicionalmente igual, não idêntico | 5 |
| apenas equivalente | 0 |

Os cinco que não são idênticos, e por quê:

| Meu teste | Alvo em C | Diferença |
|---|---|---|
| `Q5_bound_own` | `norm_J_sub_hrV_le` | escrevo ε por extenso |
| `Q7_word_T` | `Frontier.word_translate` | escrevo a face como (p.1 + v, p.2.1, p.2.2) |
| `Q7_detector_own` | `Frontier.detector_X` | uso o meu `QXv` e escrevo cov por extenso |
| `Q7_survival_own` | `Frontier.pow_T_J_X_ne_PH_of_cov_ne_zero` | uso o meu `QXv` |
| `Q7_survival_one` | `Frontier.T_J_X_ne_PH_of_cov_ne_zero` | uso o meu `QXv` |

**Redação substitutiva do critério** (linha 277). "Rederivada: resultado meu, nomeado, cujo tipo é definicionalmente igual ao do teorema de C (em 26 dos 31, estruturalmente idêntico), e cuja prova não alcança esse teorema."

A modalidade das 31 não muda. O delta completo, linha a linha, está em `A1/DELTA_70-QA1-A1.tsv` (46 linhas): 31 confrontos de tipo, 4 instâncias, 3 rótulos e 8 resultados novos.

## Impacto

| Item | Classificação | Muda o veredito? |
|---|---|---|
| 1 controles sem simetria | redação do relatório; controle novo isola a simetria | não |
| 2 medida da Versão 65, "sem execução", n = 0 | redação; especialização agora compilada | não |
| 3 mesma projeção, U(n), nomes, topologia, O-6 | redação; O-6 reduzida a esclarecimento | não |
| 4 contagens | conferem | não |
| 4 "corpo usado" em duas instâncias | **erro de classificação** em 2 de 112 linhas; fechado por sonda nova | não |
| 4 rótulo "só no tipo" | rótulo | não |
| 4 "mesmo enunciado" | critério precisado; 31/31 confirmados | não |

Nenhum item toca um tipo de C, uma lista de axiomas, o build, a reconstrução ou o confronto das passagens. O único erro que não é de redação está na minha matriz, não no candidato, e não derruba nenhuma declaração para "só lida".

## Distinções pedidas

- **Hipótese:** cov ≠ 0, ou T ≠ PH, para algum β > 0. Não suposta em nenhum resultado meu, não provada.
- **Consequência matemática, não compilada:** antes deste adendo, a forma com n na medida da Versão 65; hoje, nenhuma das que cito.
- **Prova compilada:** o que as matrizes e os logs listam, e os 26 resultados novos deste adendo (19 no espaço euclidiano, 3 na medida da Versão 65, 4 corpos de instância) mais os 31 confrontos de tipo.
- **Resultado externo, não de C:** todos os meus, os antigos e os novos.

## Limites

- Valem os do relatório 70-QA1.
- Os módulos de teste congelados não tinham olean; compilei cópias íntegras, com digest igual ao da fonte congelada. Os oleans de teste não vão na evidência.
- "Estruturalmente idêntico" ignora nomes de variáveis ligadas.
- A primeira tentativa da sonda euclidiana falhou por um nome de lema que não existe neste Mathlib (deslize meu); está preservada com o diff em `A1/attempts/try1/`. Não é refutação de nada.
- A sonda euclidiana não é o modelo Wilson e nada diz sobre T.

**HARD STOP em C.** Projeto e originais intactos; nenhum commit, branch, push, PR, CI remoto, tag, Release, DOI, depósito ou repasse; a Pedra 71 não foi iniciada.
