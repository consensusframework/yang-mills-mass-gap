# ADENDO 67-QA1-A1 — ordem dos sorteios e precisão dos registros

**Para:** Ju (somente). **De:** a mesma instância da 67-QA1 (modelo configurado `claude-fable-5-2`).
**Objeto:** C = `b30f4bce1e16bf94736ee27aa0087c5a0901e72a`, pai S66 = `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`.
**Natureza:** posterior ao congelamento. Não é nova QA1 nem refaz a primeira passagem.

**Veredito sobre C: mantido — PASS NO ESCOPO.** Nenhum ponto toca enunciado ou prova de C. A correção principal é de um texto meu: chamei de "primeiro i, depois j" um sorteio que é **primeiro j, depois i**. As contas e os teoremas próprios estão certos; o rótulo estava invertido.

## 0. Custódia

- Transporte: 12.040.470 B, SHA-256 `68a5019db2b438a381d04eb2c3625510ab3b53d1285fe477a5dee41f1db48d11`; 8 entradas, CRC limpo, sem caminho inseguro; manifesto da raiz 7/7, cobertura exata.
- Transporte anterior 18/18, igual ao que recebi; a fita anterior confere com a cópia do meu pacote.
- Quatro originais iguais ao que entreguei; ZIP da QA1 113/113; três avulsos iguais aos internos.
- Primeira passagem: **82/82**, com um único remapeamento (o nome lógico da matriz de testes lido de `67_QA1_TEST_MATRIX_first_pass_frozen.tsv`).
- Bancada: C em `b30f4bce…`, árvore limpa, 152 oleans do meu build. Nada foi regenerado.

## 1. Erros e imprecisões meus (resumo)

| # | Onde | O que estava errado | Impacto |
|---|---|---|---|
| E-1 | Relatório §3 eixo 6 (linha 87); `tests/w6_pinball.lean:202`; matriz de testes, linhas de `W6_seq` e `W6_joint_lt_seq`; preliminar congelado, linha 46 | "primeiro i, depois j" / "first i, then j": a expressão é `K j (K i f)`, que **sorteia j antes de i** | rótulo invertido; teoremas e valores corretos |
| E-2 | `tests/w4_blocks.lean:78–80` e relatório §3 eixo 4 | "block AFTER link", "link after block": ordem de operadores sem dizer que é a de operadores | ambiguidade; conteúdo correto |
| E-3 | Relatório §3 ("Nenhum enunciado mudou") | `W3_ev_gap` ganhou parâmetros de seção no tipo final | precisão |
| E-4 | `tests/w3_layers.lean:144–145` | "the estimate is applied to s = {two 0, two 1}": não há essa aplicação no congelado | comentário excessivo |
| E-5 | Relatório §7 e matriz de declarações | o critério escrito não diz que as assinaturas dos exemplos ficaram fora | 2 declarações mudam de classe sob leitura inclusiva |
| E-6 | Relatório §8, D-3 | incluí "positive linear functional", que é terminologia usual | D-3 fica mais estreito |
| E-7 | Relatório §3 | não mencionei 1 aviso de linter num teste meu (`w8`) | nenhum em C |

Os originais ficam como estão; esta tabela e as seções abaixo são a errata.

## 2. Prioridade — o que vem primeiro: ACEITO, a leitura da coordenação está certa

**Conferência pela definição.** `K ℓ g U = P (one ℓ)(bW·g) U / Z U`, e `P_one` é a integral de `g(U[ℓ ← u])` no valor novo `u`. Logo `K ℓ g U` é a esperança de `g` na configuração obtida de `U` **ressorteando ℓ**. Em `K j (K i f) Up`, a esperança de fora ressorteia j a partir de `Up`; a de dentro ressorteia i na configuração já alterada. Como operadores em funções, forma-se primeiro `K i f`; como sorteio de configurações, **j vem antes de i**. Meu texto usou a primeira ordem com palavras da segunda.

**Os três valores**, para i = `two 0`, j = `two 1`, f = 1_{i=+}, fundo `Up`, a = `pK β 12`, b = `pK β 8`:

| Procedimento | Expressão | Valor |
|---|---|---|
| bloco conjunto {i, j} | `KΛ two f Up` | p, com p = b + (a−b)·p, isto é p·(1−(a−b)) = b |
| sorteia j, depois i | `K j (K i f) Up` | b + (a−b)·a |
| sorteia i, depois j | `K i (K j f) Up` | a |

- No terceiro, j não altera a leitura de i: `K j f = f`.
- Diferença entre os dois sequenciais: (a−b)(1−a).
- **Previsão confirmada em Lean:** para 0 < β ≤ 1/40000, **p < b + (a−b)·a < a**; em β = 0 os três valem 1/2.
- Em papel: a segunda desigualdade equivale a a < 1; a primeira, a p < a, que sai de p = b + (a−b)p com p ≤ 1.

Alcance: este evento, este modelo de sinais, este fundo. Nada sobre outra dinâmica ou varredura.

**Redações substitutivas**
- Relatório, linha 87: "**Conjunto ≠ sequencial:** sortear j e depois i (`K j (K i f) Up`) dá `b + (a−b)·a`, estritamente maior que a marginal p do bloco conjunto para 0 < β ≤ 1/40000. Sortear i e depois j dá a, maior ainda."
- `w6_pinball.lean:202` e as duas linhas da matriz: "(d) THE JOINT DRAW IS NOT A TWO-LINK SWEEP: `K j (K i f) Up` composes the operators i-then-j on functions, which **draws j first and then i**, on the same exterior Up."
- Preliminar, linha 46: onde está "i then j" leia-se "the sweep that draws j and then i".
- `w4_blocks.lean:78–80` e relatório §3 eixo 4, com a mesma convenção: "`KΛ e (K (e x) f) U`: **draw the block first, then redraw the link** — equals the block (candidate D1; this is the order its header states). `K (e x) (KΛ e f) U`: **draw the link first, then the block** — also the block, trivially, because the block draw overwrites the link."

**Invariância não é igualdade com varredura.** `KΛ e (K (e x) f) = KΛ e f` diz que a lei conjunta do bloco é invariante pelo ressorteio de um elo seu. Não diz que a lei conjunta seja igual a uma varredura de dois elos a partir de `Up`: as duas varreduras acima dão valores diferentes de p e diferentes entre si.

**W9, delimitado.** `W9_cov_formula` mede dependência entre i e j **dentro do bloco, dado o exterior `Up`**. Não é correlação não condicionada entre i e k, nem covariância sob uma medida da rede. **As duas fórmulas coincidem aqui:** de v = b + (a−b)·v vem a − v = (a−b)(1−v), logo v·(a−v) = v·(a−b)·(1−v) (controle próprio `A1own_two_forms`, em Lean). A coincidência usa p = v, válida neste bloco simétrico sobre `Up`; não a afirmo para `Vm`.

## 3. Precisões

### 3.1 Modalidade — critério implementado e delta
- **Recontagem sobre a matriz original:** 10/79/10/121.
- **Convenção implementada:** para os 89 nomeados, o rastreio (VAL e TYPEONLY); para os 23 anônimos, **só o texto depois de `:=`**. As assinaturas dos exemplos não foram lidas. O §7 não diz isso.
- **Assinaturas dos exemplos** (`point2_modality.txt`): doze declarações de C aparecem nelas; dez já estavam classificadas por outra via. **Duas estavam como "lida":** `halo` (w5:93 e 96) e `FixedOne` (w7:143).
- **Sob o critério inclusivo** (definição nomeada na assinatura de exemplo próprio conta como "só no tipo"): **10/79/12/119**. A hipótese da coordenação confere; são só esses dois.
- Isso não torna `halo` nem `FixedOne` provados ou exercitados. `#check`, `#reach` e o uso de `FixedOne.unique` num exemplo não são prova da definição.
- **Posições:** o deslocamento é **+67 nos nove arquivos**; posição registrada + 67 cai numa linha `example` em 23/23. As **15 aplicações só por exemplo** estão no termo depois de `:=`, 15/15.
- As matrizes não foram trocadas.

### 3.2 Escopo dos testes
- **"Nenhum enunciado mudou" e `include μm in` (w3:98).** O alvo textual de `W3_ev_gap` é o mesmo nas duas tentativas. A primeira não elaborou (`μm` fora de escopo), então não havia tipo anterior. Com `include`, o tipo final ganhou `(μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]`, que a conclusão não menciona. Leia-se: "nenhum alvo textual mudou; um tipo final recebeu parâmetros de seção".
- **`W3_budget`, `W3_overlap`, `W3_overlap_card`** são três verificações separadas: aritmética, incidência e cardinalidade. **Não há, no congelado, aplicação da estimativa a s = {two 0, two 1}.** Leia-se o comentário como: "the two links have common neighbours and each is a neighbour of the other; nothing in the estimate asks for disjointness".
- **Como a = {i}, b = N(j) aparece em `sweep`.** No passo sucessor de `cap_layers`, `sweep` percorre a ⊆ s por indução no finset. Com s = {i, j}, se j entra por último, o ramo `second` pede `recA` para a = {i} com b ∪ N j, que partindo de b = ∅ é N(j). O `Cap` é sobre a **união** a ∪ b, sem multiplicidade; o orçamento soma |a| e |b| separadamente. Depois, ao inserir i, o ramo `second` usa (b ∪ N i) com `card_union_le` e `card_N_le`: **um vizinho repetido é pago duas vezes no orçamento**. Paga-se a mais; nunca se exige disjunção nem independência. A ordem da indução não é fixada por C.
- `A1_overlap` (seção 4) confirma as três coisas nesse caso. É **controle novo da coordenação**, não do ensaio original nem da minha primeira passagem.
- **W5.** `W5_near_decided`, `W5_own_direction`, `W5_transverse`, `W5_border`, `W5_origin_only`, `W5_inside2` são fatos em coordenadas específicas. A cota geral é `star_near`/`inBox_halo` de C, que apliquei em exemplo e não rederivei.
- **`W2_c_not_exact`.** Mostra que, para um par de exteriores, o desvio fica estritamente abaixo de δ. **Não decide o supremo** sobre todos os exteriores. O nome diz mais do que o teorema.

### 3.3 Textos e registros
- **D-3, mais estreito.** "Positive linear functional" é a terminologia usual para preservação da não negatividade: **retiro** essa parte. Mantêm-se as ocorrências de "positive tests" onde o zero é permitido (`WilsonLayerEstimate.lean:391`, `WilsonDLRUniqueness.lean:48, 67, 144`, `WilsonSpatialCovariance.lean:56, 125`) e "Meta C" contra "Goal C".
- **Avisos.** Em C: 114 blocos herdados e **0 nos seis módulos**. Fora de C: **1** aviso de linter no meu teste `w8` (primeira passagem) e **5** em `own_p6_sigma` (segunda passagem, esperados no exemplo negativo).
- **Contagens.** Primeira passagem: 89 nomes + 23 exemplos. Segunda: o controle próprio de P6 tem **2 nomes e 2 exemplos**, numa linha do TSV, além das cinco reproduções.
- **`P6_null`.** Enuncia `(μ (E ∩ B)).toReal = 0`. Para concluir `μ (E ∩ B) = 0` em ℝ≥0∞ falta usar que a massa é finita (μ é probabilidade). E o caso nulo já sai de `μ (E ∩ B) ≤ μ E = 0`, sem a ponte; o teste mostra só que a ponte é coerente com isso.
- **Cobertura.** O controle de P6 e as reproduções são da segunda passagem; nada disso é cobertura da primeira.

## 4. Controle posterior — sonda EXECUTADA e FECHADA

- **Método:** em diretório privado, meu `tests/w6_pinball.lean` **inalterado** compilado como módulo `w6_pinball` com os meus oleans de C (o log coincide com o do teste congelado); depois a sonda que o importa. Projeto, testes originais e congelado intocados.
- **`W67A1_Ordem.lean`:** compilado **sem nenhum ajuste**, primeira tentativa: **rc = 0, 0 erros, 0 avisos, 0 `sorryAx`**. Sem diff.

| Alvo | Enunciado | Axiomas |
|---|---|---|
| `A1_j_preserves_i` | `K j f = f` | trio |
| `A1_draw_i_then_j` | `K i (K j f) Up = pK β 12` | trio |
| `A1_order_gap` | diferença dos dois sequenciais = (a−b)(1−a) | trio |
| `A1_three_draws` | p < `K j (K i f) Up` < `K i (K j f) Up`, 0 < β ≤ 1/40000 | trio |
| `A1_zero` | os três valem 1/2 em β = 0 | trio |
| `A1_overlap` | {i} ∩ N(j) ≠ ∅; N(j) ∩ N(i) ≠ ∅; \|N(j) ∪ N(i)\| < \|N(j)\| + 18 | trio |

- **Controle próprio complementar** (`A1_own.lean`, primeira tentativa, rc = 0): `A1own_v_fixed`, `A1own_two_forms`, `A1own_three_values`, todos no trio.
- A sonda é da coordenação e apoia-se nos meus `W6_seq` e `W6_joint_lt_seq`. É resultado privado, fora de C.

## 5. Limites

- Não recompilei C nem refiz a auditoria.
- Os valores valem para um evento, um bloco e um fundo no modelo de sinais.
- Não investiguei o supremo da influência (3.2) nem a coincidência das duas fórmulas de W9 fora de `Up`.

## 6. Entregáveis

`ADENDO_67-QA1-A1.md` e `QA1_67_A1_evidence.zip` (fontes da sonda e do controle próprio, cópia inalterada do meu teste, comandos, ambiente, logs brutos com rc, `#check @` e `#print axioms`, conferência de modalidade, custódia; manifesto `SHA256SUMS_67-QA1-A1.txt` de cobertura exata, sem autoinclusão). Bytes e SHA-256 na mensagem.

**HARD STOP em C.** Nenhuma alteração de C ou dos originais; nenhuma matriz regenerada. Sem commit, push, PR, CI, tag, Release, DOI, Zenodo ou compartilhamento; Pedra 68 não iniciada. Devolvido apenas a Ju.
