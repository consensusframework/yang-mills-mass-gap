# RELATÓRIO 69-QA1 — auditoria Lean independente · Pedra 69 · O que resta depois do primeiro passo?

**Papel:** auditor Lean (QA1) com bancada executável, instância distinta da construtora · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` (não verifico o modelo servido além dessa declaração) · **Data UTC:** 2026-12-29 · **Alvo único:** C = `92e6896fce34c1d45504a5b7063643cde86ed297`, pai único S68 = `6b0fe0d833393aba69009f98ba1442b71952d77c` · **Transporte:** `PEDRA69_PARA_QA1.zip`, 14.670.340 B, SHA-256 `7629147506cdfc32335389ac04cae377493c148b014813a87c982ec646357466` (igual ao comunicado pela coordenação).

## Em palavras simples

Reconstruí o candidato, compilei os 166 módulos do zero, li os seis módulos novos inteiros e escrevi 119 resultados meus em Lean, mais 5 exemplos. Só depois de congelar isso abri a pasta do construtor.

O que a Pedra afirma se sustenta nos tipos: o passo no tempo atravessa a forma refletida somando índices; a forma de uma leitura centrada contrai por (q β)² a cada passo, sem prefator; isso desce a um quociente com forma definida, onde o passo é simétrico e contrativo; e as classes fixas por um passo positivo são só as constantes.

O alvo central eu refiz por conta própria: a cota de um passo sai da estimativa com prefator, da log-convexidade e do lema escalar, e o rastro confirma que minha prova não toca nenhum dos teoremas proibidos pela fita.

Veredito global: **PASS NO ESCOPO**, sem achado de mérito em C. Os dois achados de redação são em textos do construtor, não no candidato.

O desafio opcional tem resposta: **sim**. Para k ≥ 1, duas classes coincidem após k passos se e só se já coincidem após um. É resultado meu, externo a C.

## Declarações de método

**Não é auditoria cega.** Auditei as Pedras 60 a 68 nesta conversa e escrevi o adendo 68-QA1-A1. Li os seis módulos, comentários incluídos, antes de testar, e a fita nomeia os eixos e os objetivos. `SEGUNDA_PASSAGEM/` ficou fechada até o congelamento: só bytes e SHA-256 dos quatro itens.

**Dependências.** Usei cópia local do diretório de dependências da minha própria bancada da 68 (nove pins; cache de build do Mathlib baixada em 27/12). Só esse diretório foi copiado: nenhum artefato do projeto. Sem `lake update`, sem rede nesta Pedra. A primeira cópia foi cortada pelo limite de tempo do meu shell e deixou um arquivo truncado; refiz, e conferi a cópia inteira byte a byte (47.749 arquivos, 0 diferenças; `deps_copy_record.txt`).

**O que não fiz.** Não alterei nada rastreado; não fiz commit, push, PR, tag, Release, DOI; não acionei CI; não consultei o remoto, o construtor nem outro revisor. Não executei nenhum script do pacote (`reconstruir.py`, `conferir69.py`, `verificar.py`, `controles.py`, ferramentas do construtor): foram lidos.

**Linha do tempo (UTC, 29/12).** Custódia 10:39; dependências 10:40–10:46; build limpo 10:46:21–11:14:55; rodada final dos testes 11:29:59–11:33:11; congelamento **11:34:01**; abertura da segunda passagem **11:34:01** (logo após, no mesmo comando); controles 11:36; conferência final 11:41.

## 0. Custódia e execução independente

**Transporte.** 19 entradas, CRC limpo, caminhos seguros, sem links; manifesto 18/18 com cobertura exata e sem autoinclusão.

**Reconstrução isolada**, à mão, sem remoto (`git_reconstruction.txt`). Bundle verificado, cabeça única, pré-requisito S68. C tem pai único S68. As três árvores de S68 e de C conferem com `CUSTODIA.md`. Sete caminhos: seis adições em 100644 e uma linha trocada no lakefile; +1.212/−1. Diff binário **idêntico byte a byte** ao distribuído. 423 caminhos da base intactos, incluídos os 160 módulos antigos; 430 rastreados; `.github` e `docs` idênticos; `fsck` limpo; estado limpo. Lakefile: os 160 globs antigos como prefixo, os seis novos ao fim, sem duplicata. Assinatura presente, **não autenticada**.

**Rebuild próprio** (`build_full_clean.log`). `lake build` em Phase3 sem `.lake/build`: exit 0, 1.714 s.

| Conferência | Resultado |
|---|---|
| Módulos do projeto | 166 Built distintos, 0 Replayed, 0 erros, 0 `sorryAx` |
| Dependências | 0 construídas; o Lake não as listou no meu log |
| Inspeções | 1.893 = 1.784 herdadas + 109 novas, cada nome uma vez |
| Herdadas contra a QA1 da 68 | nomes, axiomas, módulo, linha e ordem por módulo idênticos |
| Novas por unidade | 34 / 5 / 3 / 7 / 38 / 22, na ordem das declarações, emitidas pelo módulo que declara |
| Axiomas das 109 | 102 com o trio, 7 com {propext, Quot.sound} |
| Blocos de aviso | 114 = 114 como multiconjunto de blocos completos; 0 nos seis módulos; 0 de dependências |
| Censo (critério do README) | 166 módulos / 56.416 LF / 3.406 linhas de declaração / 1.893 inspeções |

A referência da 68 foi autenticada dentro de S68: ZIP `0751e729…48cd`, manifesto interno 144/144, log `fa5ad739…9f94`.

**Higiene dos seis módulos** (só código). Nenhum `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `set_option`, `attribute`, macro, `elab`, instância, `local`, `scoped` ou `omit`. Nenhum `example`. `WilsonReflectedScalar` importa só Mathlib.

## 1. Primeira passagem: oito eixos

Dez arquivos fora da árvore: **119 resultados nomeados** (105 teoremas, 14 definições) e **5 exemplos anônimos**, todos fechados, 0 erros e 0 avisos na rodada final. Axiomas dos nomeados: 107 com o trio, 5 com {propext, Quot.sound}, 7 com {propext}. Cada um tem `#check @` e `#print axioms` individuais.

Classifiquei os testes **por natureza**, nome a nome, e não por padrão no nome:

| Natureza | Quantos |
|---|---:|
| rederivação de um enunciado de C | 14 |
| aplicação | 30 |
| cálculo de valores | 16 |
| contraexemplo com uma hipótese retirada | 5 |
| testemunha ou discriminador | 18 |
| extensão própria (não é enunciado de C) | 14 |
| auxiliar | 22 |

As falhas das tentativas foram todas deslizes meus de elaboração; nenhuma é refutação. Estão preservadas em `tests/attempts/` (seis rodadas).

### Eixo 1 — Translação: PASS NO ESCOPO

- `Tn n` lê o elo **n passos depois** (base + n·e₀), por `rfl`. O sinal oposto e o suporte não deslocado são refutados numa configuração de sinais.
- n = 0, composição nas duas ordens, cardinalidade e `Pos` conferidos; as alturas sobem 2n, não n.
- `map_T_eq` é `HasLocalLaw.unique` aplicado a `HasLocalLaw.map_T`. Hipóteses reais: `Regime` e `HasLocalLaw`. Reexecutei, e reobtive a média por `integral_map`.
- O rastro confirma que nenhuma simetria, nem `muInf`, entra no fecho de `map_T_eq`.

### Eixo 2 — Reflexão: PASS NO ESCOPO

- ρ e θ conferidos em elos temporais e espaciais de origem negativa.
- Os dois lados de `T_θ` num elo temporal dão o mesmo valor, com o −e₀ e a inversão visíveis.
- Translação e reflexão **não comutam**: a reflexão manda a translação na oposta (testemunha).
- Reprovei o transporte por mudança de variável sob a invariância de μ, sem usar `B_Tn_left`, `B_Tn_Tn` nem `integral_Tf`. Os índices **somam**, à direita e à esquerda.
- Na lei de sinais, B(T₁X, T₁X) = 0, enquanto uma diferença m − n = 0 daria B(X, X) = 1.
- Basta mensurabilidade no transporte; integrabilidade só aparece adiante, na bilinearidade sobre V.

### Eixo 3 — Camadas: PASS NO ESCOPO

- A variação ±2 numa camada é atingida num elo do plano. Num elo **temporal** (altura ímpar) ela é só ±1: enunciado meu, mais fino que `z_mem_N`.
- r = 0 é vácuo; a primeira camada mantém a cota; a segunda perde exatamente 2.
- **Exemplo discriminante** para n = 1: a separação vale em profundidade 2n = 2 e **falha** em 2n + 1 = 3 (o espelho do elo deslocado é alcançado em dois passos de plaqueta).
- Falha geométrica não é falha numérica: em β = 0 a cota com o expoente de profundidade 3 continua verdadeira.

### Eixo 4 — Lema escalar: PASS NO ESCOPO

- Não há hipótese de sinal sobre M, e não é necessária: 0 ≤ M já segue em n = 0.
- d = 0 e a₀ = 0 anulam a sequência; a geométrica atinge a **igualdade**; d ≥ 1 é permitido (com d = 1, uma sequência limitada, não negativa e log-convexa é não crescente).
- Reobtive `geom_succ` e `geom_all` a partir de `geom_step`, com o deslocamento de índice escrito.
- Três hipóteses efetivas, três contraexemplos: sem log-convexidade (1, 1, 0, …); com a dominação só num prefixo n ≤ N, para todo N (a constante 1 contra d = 1/2); sem não negatividade (a constante −1, d = 2).

### Eixo 5 — Contração (alvo central): PASS NO ESCOPO

- **Cota de um passo refeita** (`W5_one_step_own`): para f centrada, B(T₁f, T₁f) ≤ (q β)²·B(f, f). Usei só a estimativa com prefator (`Q_Tn_le`), a API da 68, a log-convexidade própria e `geom_step`. O rastro registra que `Q_Tn_one_le`, `Q_Tn_le_pow`, `Q_Tn_le_general`, `Q_logconvex`, `geom_all` e o quociente **não** estão no seu fecho.
- **Log-convexidade refeita** com os dois índices n e n + 2 de Cauchy–Schwarz, movendo um único passo com `B_Tn_left`.
- **n passos por outra rota**: iterando a cota de um passo sobre a leitura transladada, que continua centrada, positiva e local.
- **Média não nula**: a parte centrada contrai, o quadrado da média fica.
- **Uniformidade**: s e C não aparecem na cota final.
- A constante 1 **não** contrai: sem centrar não há contração estrita.
- Três grandezas distintas: (q β)² para a diagonal; q β para a raiz da diagonal; e q(β²), que é outra coisa — em β = 1/40000, q(β²) < (q β)².
- As três simetrias e q < 1 entram pela estimativa com prefator e por `B_sq_le` (rastro).

### Eixo 6 — Quociente: PASS NO ESCOPO

- A testemunha de localidade não faz parte do elemento: dois suportes, mesmo elemento e mesma classe, por `rfl`.
- Troca de representante, e o **teste simultâneo** f + u, g + v com u, v nulos: mesmo valor da forma, pelo quociente e diretamente em V.
- `Nul` é radical dos dois lados; a forma é definida; Cauchy–Schwarz desce às classes (enunciado meu).
- A média é linear nas classes e é o produto com a classe de 1; o passo é estável no espaço nulo.
- Na lei de sinais: **Y é função não nula de classe zero**, e **Y·Y = 1 não é de classe zero**. Uma operação pontual não linear não respeita a equivalência.

### Eixo 7 — Semigrupo e projeção: PASS NO ESCOPO

- Decomposição ortogonal **polarizada**, para duas classes: Bq(x, y) = m(x)·m(y) + Bq(x − Px, y − Py). C enuncia a diagonal.
- Bq(Ω₀, Ω₀) = 1; P² = P; os dois produtos com `TnQ`.
- Cota centrada para classes de **mesma média**, sem representante fixo.
- n = 0 é a identidade. Em β = 0 o passo **é** a projeção P de n = 1 em diante. No regime, (q β)² ≤ (27/5000)².
- Sobre o quociente não há `NormedAddCommGroup`, `Inner` nem `MetricSpace`. Ver a observação O-1 sobre topologia.

### Eixo 8 — Rigidez: PASS NO ESCOPO

- **Classes fixas refeitas sem limite**: uma única aplicação da cota centrada, a desigualdade estrita (q²)^k < 1, positividade e definitude. Não usei `eq_P_of_fixed`, `TnQ_mul_fixed` nem `eq_zero_of_TnQ_eq_neg`.
- **O caso −1 por rota direta**: a média se anula, a forma é preservada por x ↦ −x, a cota centrada fecha. Sem ponto fixo nem projeção.
- **k = 0 falha** na lei de sinais: a classe de X é fixa pela potência zero e não é a sua projeção.
- A diagonal de um número **par** de passos é um quadrado. Para um passo não há nada do gênero em C, e C não afirma.
- **Obstrução abstrata**, que não é contraexemplo para a lei Wilson: em ℝ, T n x = (−1/2)ⁿ x é semigrupo simétrico e contrativo, com diagonal de dois passos não negativa e diagonal de um passo negativa.
- Em β = 0 a diagonal de um passo vale m(x)² ≥ 0: dali não sai contraexemplo.

### Desafio opcional externo

**Resultado meu, que não é conteúdo de C.**

Para k ≥ 1 e duas classes x, y: **TnQ k x = TnQ k y ⟺ TnQ 1 x = TnQ 1 y** (`W9_main`, provado em Lean).

A prova usa linearidade, a lei de semigrupo, a simetria do passo para Bq e a definitude: se o passo duplo anula z, então Bq(Tz, Tz) = Bq(z, T²z) = 0 e Tz = 0; uma indução desce de k a 1. Nos passos da minha prova não entram injetividade, dimensão finita, positividade de um passo, completamento, teorema espectral nem a contração. O quociente em que tudo isso vive, porém, é o de C, construído sob as hipóteses de C.

- **Não há perda exata de distinção só na segunda ou na terceira etapa**: o que é distinto após um passo fica distinto para sempre (`W9_no_late_loss`).
- **Comparação quantitativa**: classes de mesma média, distintas após um passo, nunca se fundem, mas a distância ao quadrado cai por ((q β)²)ⁿ (`W9_distinct_but_close`).
- **Limite k = 0**: a equivalência **falha** na lei de sinais. O passo anula a classe de X, que não é nula (`W10_k0_fails`).

## 2. Congelamento e confronto

Congelamento às 11:34:01Z: `first_pass_freeze.txt`, 130 entradas, SHA-256 `2c9cb503…c218`. Os congelados seguem intactos (130/130 reconferidos ao fim).

**Custódia da segunda passagem.** Quatro itens 4/4. Manifestos reproduzidos: evidências L 57/57, transporte L 15/15, evidências A 124/124 + 54/54, transporte A 9/9 + 3/3.

**Confronto A → L → C** (`second_pass_promotion.txt`).

- A proposta da coordenação (`proposta/`) é idêntica a C nos sete arquivos; idem as fontes promovidas na evidência L.
- De A para C há 30 trechos diferentes: 20 de comentário ou docstring, 6 blocos de inspeção acrescentados, 4 imports. **O texto só de código é idêntico nos seis módulos.**
- Os 109 tipos impressos pelo integrador limpo de A coincidem com meus `#check @`.
- `MATRIZ_A_L.tsv`: 109 linhas na mesma ordem; a linha de **declaração** e a linha de **inspeção** em L coincidem com as minhas; nenhuma linha de declaração deslocou entre A e L.
- Espécies: 92 teoremas, 8 `def`, 8 `noncomputable def`, 1 `abbrev`.

**Logs do construtor com meus leitores** (`second_pass_builder_logs.txt`). Rebuild integral: 166/0, 114 blocos, 1.893 inspeções com nomes, axiomas e posições iguais ao **meu** build. Build dirigido: 6 Built + 98 Replayed do projeto, 109 listas novas iguais às minhas.

**Controles reproduzidos com meus oleans**, fontes sem alteração (`second_pass_controls.txt`):

| Controle | rc | Resultado |
|---|---|---|
| `W69_Tests.lean` | 0 | saída vazia, como a do construtor |
| `W69_Integrator.lean` | 0 | 107.745 B, idêntico byte a byte ao stdout do construtor **e** ao integrador limpo de A |
| `Pontes69.lean` | 0 | três pontes com o trio; saída igual à do construtor |

- **Os 169**: 109 da biblioteca, com listas iguais ao meu build e tipos iguais ao meu `w0`; **60 externos** (51 teoremas, 5 `def`, 4 `noncomputable def`). As três pontes ficam à parte.
- **`bridge69_same_mean`** limita a **distância ao quadrado** (diagonal de Bq) por ((q β)²)ⁿ; um comprimento contrairia por (q β)ⁿ. É o mesmo enunciado do meu `W7_same_mean`.
- **`bridge69_fixed_iff`** é igualdade **no quociente**, não igualdade pontual de representantes.
- **`bridge69_zero_rate`** corresponde ao meu `W7_beta0_step_is_P`.

Não atribuo nenhum desses controles a C.

**Adendo, ponto a ponto** (`second_pass_addendum.txt`).

- Confirmados: 156 entradas = 125 arquivos + 31 diretórios; pass1 difere do log limpo só pelo rodapé; 109 = 92 + 8 + 8 + 1 e 60 externas; o integrador não soma declarações; os fatores 729/25.000.000 e 27/5000.
- **Sonda original**: recompilei-a nos meus oleans. A original falha com 1 erro na linha 18 (`#check @ρ` ambíguo entre `S68.ρ` e `Ext.ρ`); a cópia reparada, que muda só essa linha, compila. É **confirmação independente** da observação contemporânea do construtor. Eu mesmo esbarrei na mesma ambiguidade na primeira passagem.
- **T9**: o enunciado prova Bq = 2, que é a diagonal (norma ao quadrado). A cópia do transporte difere do original em três linhas: os dois comentários corrigidos e o import.
- **Registros do remoto** (18:02, 18:45, 22:51 e 23:38 UTC): são **observações contemporâneas do construtor**. Não consultei o remoto; não há confirmação independente.

**Achados nos textos do construtor** (não em C):

- **S-1 (redação, `RELATORIO_69-L.md` §2).** "0 erros, 0 avisos" no build dirigido vale **só para os seis módulos novos**. O log bruto traz 102 avisos de 43 módulos herdados reexibidos e 4.599 de dependências. Texto sugerido: "0 avisos nos seis módulos novos".
- **S-2 (redação, adendo §1 e relatório A).** "18 compilações (10 com erro, 8 finais)": pelos `out.log`, 9 terminam com rc = 1 e 9 com rc = 0. A tentativa `quotient5` tem rc = 0, sem erros, com dois avisos, e foi substituída. Texto sugerido: "9 com erro, 1 sem erro e substituída, 8 finais".

Outras duas notas. O build dirigido reaproveitou artefatos do projeto copiados da bancada de A (os 98 Replayed), logo não é evidência independente; o rebuild integral é, e o meu também. E vários testes do construtor coincidem com os meus em desenho (o exemplo da separação em n = 1, a sequência sem log-convexidade, o modelo abstrato com −1/2): a fita é a mesma, e os meus estavam congelados antes da abertura.

**Diferença entre passagens:** nenhuma no parecer.

## 3. Matrizes

**Declarações** (`69_QA1_DECLARATION_MATRIX.tsv`, 109 linhas de dados, 10 colunas). Nome qualificado, espécie, módulo, linha da declaração e linha da inspeção separadas, tipo, axiomas, modalidade exclusiva, referência e critério aplicado.

| Modalidade | Total | Teoremas | Definições |
|---|---:|---:|---:|
| rederivada | 15 | 15 | 0 |
| aplicada | 55 | 45 | 10 |
| só no tipo | 6 | 0 | 6 |
| lida | 33 | 32 | 1 |

O critério separa teorema de definição. Para teorema, "aplicada" é uso da **prova** num termo meu. Para definição, "aplicada" é uso do **corpo** (desdobramento explícito ou definicional, listado à mão); "só no tipo" é uso apenas do **nome**, incluídas as assinaturas dos exemplos e as notações locais dos meus arquivos. `Bv`, `Bq`, `mq`, `TnQ`, `Ω₀` e `P` estão "só no tipo": uso os nomes e obtenho as propriedades por lemas de C. Nenhuma declaração está "aplicada" só por corpo de exemplo anônimo.

Duas das rederivadas seguem a rota de C e estão marcadas como reexecução (`map_T_eq`, `z_mem_N`).

**Testes** (`69_QA1_TEST_MATRIX.tsv`, 133 linhas de dados, 12 colunas): 124 da primeira passagem, prefixo idêntico byte a byte ao congelado, e 9 da segunda. Colunas e quebras de linha validadas nas duas matrizes.

Não houve correção posterior ao congelamento em nenhuma das duas matrizes.

## 4. Achados e observações

**Em C: nenhum achado de mérito e nenhuma imprecisão de redação.**

Observações, que não são defeitos de enunciado:

- **O-1.** A busca de instâncias encontra um `TopologicalSpace` no quociente. Ele vem do Mathlib (quociente de um subtipo da topologia produto de `Ω G → ℝ`), não é construído por C e nada tem a ver com Bq. O texto de C continua exato: não se constrói completamento, instância de Hilbert nem norma de operador. Fica o aviso: uma futura frase com "contínuo" sobre `Hq` cairia nessa topologia alheia.
- **O-2.** `WilsonReflectedTranslate` importa `WilsonSignPhotograph` e `WilsonUnitaryReflection`, embora suas declarações não usem lei de sinais nem U(n).
- **O-3.** A profundidade 2n de `sep_shift` é exata para a condição geométrica no meu exemplo com n = 1. C diz apenas que não afirma otimalidade geral.
- **O-4.** O README em C é idêntico ao de S68.

## 5. Veredito

| Eixo | Veredito |
|---|---|
| 0 Custódia, reconstrução, rebuild | PASS NO ESCOPO |
| 1 Translação | PASS NO ESCOPO |
| 2 Reflexão | PASS NO ESCOPO |
| 3 Camadas | PASS NO ESCOPO |
| 4 Lema escalar | PASS NO ESCOPO |
| 5 Contração | PASS NO ESCOPO |
| 6 Quociente | PASS NO ESCOPO |
| 7 Semigrupo e projeção | PASS NO ESCOPO |
| 8 Rigidez | PASS NO ESCOPO |
| Segunda passagem | consistente; S-1 e S-2 em textos do construtor |
| **Global** | **PASS NO ESCOPO** |

**Escopo.** O que está provado: no regime 0 ≤ β ≤ 1/40000, com `HasLocalLaw` e as três simetrias como hipóteses, a diagonal da forma refletida de uma leitura local centrada da metade fechada positiva contrai por ((q β)²)ⁿ sob n passos; isso desce a um espaço vetorial real com forma bilinear definida e um semigrupo de aplicações lineares simétricas e contrativas; e as classes fixas por um passo positivo são as da reta de Ω₀.

**Não se afirma**, nem eu afirmo: completamento do quociente, positividade do passo único, espectro, gap físico ou de massa, limite do contínuo. U(n) não foi instanciado em C nem nos meus testes.

**Limites desta auditoria.** 33 declarações foram apenas lidas e tipadas. Os contraexemplos compilados são cinco e cobrem hipóteses do lema escalar, a centragem e k ≥ 1; as demais hipóteses não foram atacadas. Os controles em Python não foram executados. A assinatura do commit não foi autenticada. O remoto não foi consultado. As dependências vêm da minha bancada anterior. Não verifico a identidade do modelo além do que o ambiente declara.

**HARD STOP em C.** Nenhuma alteração rastreada, commit, push, PR, CI remoto, tag, Release, DOI, Zenodo, contato com outros revisores ou Pedra 70.
