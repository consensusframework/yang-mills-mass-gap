# RELATÓRIO 70-QA1 — reprodução e ataque em Lean · Pedra 70

**Papel:** auditor Lean (QA1) com bancada executável, instância distinta da construtora · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` (não verifico além dessa declaração) · **Data UTC:** 2026-12-30 · **Alvo:** C = `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9`, pai único S69 = `121378ea4a976be432efdc514d3e304ac1da7203` · **Transporte:** `Fita70QA1.zip`, 16.103.610 B, SHA-256 `d078c1b583c3c7a3149638badbcf80dbb35e2089b3acbd57db545fcb36c702d5`, igual ao comunicado na entrega.

## Em palavras simples

Reconstruí o candidato sem remoto, compilei os 169 módulos do zero, li as 897 linhas novas e escrevi 151 resultados meus em Lean. Só depois de selar tudo isso abri o pacote do construtor.

**Veredito global: PASS NO ESCOPO**, nos oito eixos. Nenhum achado de mérito em C.

O que a Pedra afirma se sustenta nos tipos. O quociente da 69 ganha um espaço de Hilbert real H. O passo de tempo vira um operador T autoadjunto de norma no máximo 1. As potências de T convergem em norma para a projeção PH sobre as constantes, com taxa qⁿ. T é igual a PH exatamente quando toda leitura de plano tem diagonal conexa nula. No modelo de sinais, essa diagonal em X é a covariância de X com Y.

Refiz por conta própria 31 das 112 declarações e generalizei outras 4. Para cada uma dessas 35, um rastro confirma que a minha prova não alcança o teorema que ela substitui.

O que **não** está provado, e C não afirma: que T seja diferente de PH para algum β > 0, que a covariância seja não nula, que T seja positivo.

Os três achados são de redação e estão no relatório do construtor, não no candidato.

O desafio opcional fechou: a desigualdade vale, e vale também a cota para os sinais. É resultado meu, externo a C.

## Declarações de método

**Não é auditoria cega.** Auditei as Pedras 60 a 69 nesta conversa, com os adendos. Reaproveitei código meu da 69: os lemas do modelo de sinais, o argumento do núcleo por metades e o rastreador. Li os três módulos, comentários incluídos, antes de testar. O arquivo `02_SO_APOS_CONGELAR.zip` foi tratado como bytes opacos até o congelamento.

**Dependências.** Cópia local do diretório de dependências da minha bancada da 69 (nove pins; a cache do Mathlib foi baixada em 27/12). Só esse diretório: nenhum artefato do projeto. Sem `lake update`, sem rede. Conferida por lista e byte a byte: 47.749 arquivos, 0 diferenças.

**O que não fiz.** Nenhuma edição do projeto, commit, push, PR, tag ou publicação. Não consultei o remoto, o construtor nem outro parecer. Não executei nenhum script dos pacotes; foram lidos.

**Linha do tempo (UTC).** Custódia 15:22; reconstrução 15:23; build limpo 15:25:23–15:50:41; rodada final dos testes 16:20:52–16:30:15; congelamento concluído **16:31:34.998**; abertura da segunda passagem **16:31:35.030**; externos do construtor 16:33:30–16:38:52. O registro sequencial está em `SEQUENCE_LOG.txt`. Os dois eventos estão a 32 ms um do outro, no mesmo comando, nessa ordem.

## 0. Identidade, reconstrução e build

**Transporte.** 14 entradas, nomes seguros, CRC limpo, manifesto 13/13 com cobertura exata. O arquivo da segunda passagem confere com o SHA da fita.

**Reconstrução sem remoto** (`git_reconstruction.txt`).

- Base ZIP: 445/445 caminhos conferidos em modo, tamanho, SHA-256 e blob. Um único 100755. A árvore recalculada e o `S69.raw` reproduzem S69.
- Bundle verificado, pré-requisito S69, cabeça `refs/heads/stone70` = C. `C.raw` idêntico ao objeto.
- As três árvores de S69 e de C são as de `CUSTODIA.md`. As duas listagens `.tree` coincidem com as minhas.
- Diff binário **idêntico byte a byte** ao distribuído (64.340 B). Quatro caminhos, todos 100644: três adições (509, 234, 154 linhas) e uma linha trocada no lakefile. +898/−1.
- 444 caminhos antigos idênticos; 166 módulos herdados intactos; `.github` idêntico.
- A árvore obtida por outra via, aplicando o patch sobre a base, é a de C.
- Assinatura presente, **não autenticada**.

**Antes de construir.** Lakefile: os 166 globs antigos como prefixo, três acrescentados, sem duplicata. Toolchain 4.15.0. Os nove pins conferem com os HEADs, sem modificações locais. O workflow não mudou; os três comandos exclusivos do CI não entram nas contagens.

**Build próprio** (`build_full_clean.log`). `lake build` em Phase3, sem `.lake/build` anterior: exit 0, 1.518 s.

| Conferência | Resultado |
|---|---|
| Projeto | 169 Built distintos, 0 Replayed, 0 erros, 0 `sorryAx` |
| Dependências | 0 Built, 0 Replayed no meu log |
| Inspeções | 2.005 = 1.893 herdadas + 112 novas, cada nome uma vez |
| Herdadas contra `cert585.tsv` | arquivo, linha, nome e lista iguais, como multiconjunto |
| Novas contra o meu inventário | 1:1 por módulo, linha do `#print` e nome, na ordem das fontes; 75/23/14 |
| Axiomas das 112 | 110 com o trio, 2 com {propext, Quot.sound} |
| Formas reconhecidas | 224 listas em várias linhas, 29 vazias |
| Avisos | 114 blocos = os 114 de `avisos585.json` como multiconjunto de blocos completos; 0 nos três módulos; 0 de dependências |
| Manifesto e árvore | inalterados antes e depois |

O mapa nome→axiomas das 1.893 herdadas também coincide com o meu log da 69.

**Controle textual de C.** 169 módulos, 57.313 LF, 3.514 pela regex da 69, 2.005 linhas `#print axioms`. As quatro `noncomputable instance` (Hilbert, linhas 50, 53, 81, 84) ficam fora da regex, como a custódia avisa.

**Higiene dos três módulos.** Nenhum `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `set_option`, `attribute`, macro, `elab`, notação ou `example`. Quatro instâncias, todas sobre o portador novo `E`. Um `omit … in` (Plane, linha 51).

## 1. Primeira passagem: oito eixos

Doze arquivos fora da árvore, compilados contra os meus oleans. São **148 teoremas e 3 definições** meus (151 resultados distintos; duas definições auxiliares são recompiladas em cinco arquivos), **8 exemplos anônimos** e **147 sondas**. Na rodada final, 0 erros e 0 avisos nos onze arquivos feitos para passar. O décimo segundo termina com rc 1 de propósito: registra cinco nomes ambíguos.

Natureza dos resultados nomeados, classificada à mão, um a um:

| Natureza | Linhas |
|---|---:|
| rederivação | 31 |
| generalização | 7 |
| aplicação | 27 |
| especialização | 13 |
| controle negativo | 8 |
| extensão própria | 33 |
| testemunha | 14 |
| auxiliar | 26 |

As 26 linhas auxiliares incluem as dez das duas definições repetidas. As falhas das tentativas foram todas deslizes meus de elaboração; nenhuma é refutação. Estão em `tests/attempts/` (nove rodadas).

### Eixo 1 — Objeto e cobertura: PASS NO ESCOPO

- As 112 declarações têm tipo e axiomas impressos fora do build, uma a uma, com listas iguais às do build.
- Modalidade mais forte por declaração: **31 rederivadas, 4 generalizadas, 74 aplicadas, 3 só no tipo, 0 só lidas**.
- Das 21 definições e instâncias, 18 tiveram o **corpo** usado (lido de volta por `rfl`). As três restantes (`UE`, `UEL`, `T`) entram só pelo nome, com as propriedades vindas de lemas de C.
- As quatro instâncias foram testadas: nenhuma segunda estrutura de grupo ou de módulo escondida na estrutura normada.

### Eixo 2 — Portador e métrica: PASS NO ESCOPO

- **Antes e depois.** Só com o módulo da 69 importado, e depois com a Pedra 70, a busca de instâncias não encontra norma, produto interno, métrica nem estrutura uniforme em `Hq`. A topologia encontrada é a mesma nos dois casos: a topologia quociente do Mathlib.
- **Em E** a única topologia encontrada é a da norma construída a partir de Bq. O termo da instância não contém a topologia produto.
- **Em H:** completo, com produto interno, por instância.
- A identidade da distância ao quadrado foi refeita pela métrica do completamento, sem `dist_ι_sq` nem `norm_ι_sq`.
- **Sinais em β = 0:** ‖JX‖ = 1, vetor não nulo. E Y tem E[Y²] = 1 com classe **nula**: energia L² positiva não impede classe zero.
- Não comparei as duas topologias, nem suponho que sejam iguais ou diferentes.

### Eixo 3 — Extensão e simetria: PASS NO ESCOPO

- Refeitos: a extensão na imagem densa, a unicidade, o entrelaçamento das potências, a simetria e a autoadjunção.
- **A unicidade vale além do enunciado:** qualquer aplicação **contínua** que coincida na imagem é T, mesmo sem linearidade. Não exibi competidor descontínuo.
- n = 0, 1, 2 especializados. O adjunto real de T é T.
- O produto interno a dois passos, polarizado, e a diagonal não negativa de toda potência **par**.
- **O limite do que se diz de um passo:** ⟨Tu, u⟩ = ⟨ω, u⟩² mais uma parte centrada cujo módulo é no máximo q‖u − PHu‖². O **sinal** dessa parte não sai dos fatos provados.
- **Autoadjunto não é positivo.** Controle abstrato em ℝ×ℝ: simétrico, vetor unitário fixo, as duas ordens de composição com a projeção, contração q por passo, diagonal de dois passos não negativa, e diagonal de um passo **negativa**. O modelo não realiza a lei, o quociente, J, a densidade do plano nem o detector; q é um número livre.

### Eixo 4 — Constantes e contração: PASS NO ESCOPO

- Imagem de PH: exatamente a reta de ω. Núcleo: o ortogonal da reta. Idempotência e as duas ordens de composição, como igualdades de operadores, para toda potência.
- **Refeitos sem os alvos:** Pitágoras, ‖Tu‖ ≤ ‖u‖, a cota pontual, a cota em norma de operador, o limite, o caso q = 0, a estabilidade e o critério dos pontos fixos. Parti dos enunciados da 69 no quociente e da densidade.
- ‖T‖ = 1 e ‖PH‖ = 1, exatamente.
- Segunda rota para n ≥ 1: (T − PH)ⁿ = Tⁿ − PH e submultiplicatividade.
- **n = 0:** a cota lê ‖1 − PH‖ ≤ 1, com q⁰ = 1 mesmo quando q = 0. Nos sinais em β = 0 ela é **atingida**: T = PH, PH ≠ 1 e ‖T⁰ − PH‖ = 1.
- **k = 0:** o critério dos fixos é falso (controle negativo nos sinais). A estimativa de estabilidade em k = 0 é trivial e verdadeira.
- A cota pontual tem constante uniforme, por isso dá a cota de operador; o limite de operadores implica o pontual.

### Eixo 5 — Densidade do plano: PASS NO ESCOPO

- **Qual identidade de risco:** o erro ao quadrado em H é exatamente o excesso de risco Risk(h_r) − L da 68 (`risk_sub_L`). A cota em norma sai dali porque os dois lados são não negativos.
- Cota refeita, com ε escrito por extenso. Limite em H e erro em profundidade 0.
- A imagem de J é a imagem de ι; toda classe passa ao completamento.
- **A fórmula L² é do plano.** Em geral ‖Jf‖² = E[f²] − L(f). Controle negativo: sem a hipótese de plano, ‖JY‖² = 0 com E[Y²] = 1.
- **Denso, fechado, representável.** Em β = 0 todo observável local é representado **exatamente** por um de plano. Para β > 0 esse argumento dá só densidade; não sei se o conjunto do plano é o espaço todo.

### Eixo 6 — Detector e colisões: PASS NO ESCOPO

- As duas direções do detector. A difícil refeita com um lema meu, por polarização, válido em qualquer espaço com produto interno real. C usa outro truque.
- Detector polarizado, em pares de leituras de plano, e lido como integrais.
- Colisões em k ≥ 1 refeitas pelo meu lema do núcleo.
- **k = 0:** falso (sinais, β = 0). **Sem simetria:** falso (aplicação nilpotente em ℝ×ℝ; não é o modelo Wilson).
- **Mesma projeção.** T ≠ PH se e só se existe um par de mesma projeção que nunca colide em passo positivo. Com T = PH todo par assim colide no primeiro passo. A distância tende a zero sem que haja igualdade em tempo finito.

### Eixo 7 — Ponte de sinais: PASS NO ESCOPO

- **Índices e orientação.** O passo leva a leitura do tempo j ao tempo j + n. Tn 1 X = Y refeito. A orientação inversa é refutada: Tn 1 Y ≠ X.
- **Parâmetros.** `cov` e `CovPos` dependem só de μ; β não é parâmetro. Quantificadores: para toda μ com a lei, a premissa é sobre aquela μ.
- **Identidade de detecção** refeita por outra rota, pela leitura geral e por Θ X = X.
- Sobrevivência condicional refeita a partir dela.
- **β = 0:** cov = 0 por integração **direta**, sem passar por H. Lá `CovPos` é falsa.
- A premissa da lei local é satisfazível para todo β do regime.
- Nada foi inferido sobre não nulidade ou sinal em β > 0.

### Eixo 8 — Hipóteses, robustez e alcance: PASS NO ESCOPO

- **Instanciação concreta**, sem medida suposta: modelo de sinais, todo β do regime; e **U(n)**, medida de Haar, traço real normalizado. A ponte de sinais não tem análogo em U(n).
- **Onde entram as hipóteses** (cadeias impressas). O regime entra na própria estrutura de H: `T` → norma de `E` → núcleo do produto interno → simetria de Bq → `S68.B_symm` → `q_lt_one`. A taxa entra na cota por `Bq_TnQ_le_pow`. A densidade usa o risco da 68. A equivalência de colisões alcança `q_lt_one` só pela construção, não pela cota.
- **Nomes.** Com os namespaces naturais abertos juntos, `T`, `H`, `J` e `ω` ficam ambíguos.
- Os comentários e docstrings foram lidos contra os tipos.
- Nenhuma conclusão espectral, de gap físico ou de limite contínuo.

## 2. Desafio opcional externo

**Resultados meus; não são conteúdo de C nem afetam o veredito.**

**Compilado.** Para todo espaço com produto interno real, toda aplicação contínua simétrica A, todo vetor z e todo n ≥ 1:

‖A z‖ⁿ ≤ ‖Aⁿ z‖ · ‖z‖ⁿ⁻¹

Especializações compiladas: T em H com z = u − PH u (a forma da fita), e T em H para qualquer z.

A prova: n ↦ ‖Aⁿ z‖ é log-convexa, por Cauchy–Schwarz entre os passos n e n + 2. Uma sequência não negativa log-convexa tem razões não decrescentes; escrevi isso em produto, sem divisão, o que cobre todos os zeros.

- Sem hipótese de taxa, de diagonal positiva ou de não anulação. O rastro confirma: o lema abstrato não alcança `q_lt_one`.
- **n = 1** é igualdade.
- **n = 0** com expoente truncado é falso, já em u = 0.
- **Sem simetria** é falso: controle abstrato nilpotente em ℝ×ℝ com a norma do máximo.

**Sinais, compilado** para todo β do regime e toda μ com a lei local:

|cov|ⁿ ≤ ‖Tⁿ(J Xv) − PH(J Xv)‖, para n ≥ 1

Usa a identidade de detecção de C (aplicada), ‖J Xv‖ = 1 e a desigualdade acima. Compilado também na medida da Versão 65, sem supor existência de μ.

**Quando a cota inferior informa.** Com a cota superior de C: |cov|ⁿ ≤ ‖Tⁿ JX − PH JX‖ ≤ qⁿ, e em particular |cov| ≤ q β. Só informa se cov ≠ 0, o que não está estabelecido para nenhum β > 0. Em β = 0 os dois lados são zero.

**Prova matemática sem execução:** nenhuma. Tudo o que afirmo aqui foi compilado.

## 3. Congelamento e segunda passagem

**Congelamento.** Subdiretório `01_first_pass_frozen/`, 112 arquivos, manifesto fora dele. SHA-256 do manifesto: `c627b1e62245c64f9ae0496466406eb9b716ca39b8ce8070cf40ed28ea8b78c6`. Reconferido ao fim: 112/112. Não houve abertura antes da hora.

**Custódia da segunda passagem.** Cinco manifestos, distintos entre si:

| Manifesto | Resultado |
|---|---|
| arquivo 02 | 4/4 |
| `Fita70L.zip` | 19/19 |
| `STONE70L_evidence.zip` | 53/53 |
| `Fita70A.zip` (transporte da bancada A; outro manifesto de 19) | 19/19, e 3/3 da base aninhada |
| `STONE70A_evidence.zip` | 124/124 |

Cópias idênticas conferidas: a proposta e C nos quatro arquivos; o patch, o diff distribuído e o meu diff; os dois bundles; as tabelas de referência; adendo e relatórios contra as cópias internas.

**A → L → C** (`promotion.txt`).

- O texto **só de código** é idêntico nos três módulos (285, 142 e 85 linhas). As 112 declarações têm a mesma espécie, o mesmo nome e a mesma ordem.
- 16 trechos diferem: 6 de cabeçalho, 1 título de seção, **4 docstrings de declaração**, 2 imports, 3 blocos de inspeção.
- Inventário do construtor: 112/112 linhas iguais às minhas em módulo, espécie, linha de declaração, linha do `#print` e axiomas. Os 70 externos são todos de `S70.Tests`: 59 teoremas, 6 `def`, 5 `abbrev`.

**Logs do construtor com o meu leitor** (`builder_logs.txt`).

- Rebuild integral: projeto 169 Built / 0 Replayed; 2.005 inspeções iguais às do **meu** build, como multiconjunto e na ordem dentro de cada arquivo; 114 blocos de aviso do projeto.
- Build dirigido: 3 Built; 1.436 Replayed = 104 do projeto + 1.332 de dependências; 0 avisos nos três módulos. Reaproveita artefatos da bancada do construtor, logo não é evidência independente.

**Externos reproduzidos sem ajuste, contra os meus oleans.**

| Arquivo | rc | Resultado | Comparação com o log do construtor |
|---|---|---|---|
| `T70L_Tests` | 0 | 12 linhas de saída | **bytes** iguais (478 B) |
| `T70L_Sonda` | 0 | 182 tipos e 182 listas | **bytes** iguais (149.418 B); igual também ao integrador da bancada A |
| `T70L_Pontes` | 0 | seis tipos, seis listas com o trio | **bytes** iguais (6.606 B) |

Três níveis de igualdade, para não confundir:

- **De bytes:** os três logs acima.
- **De conteúdo normalizado:** os 112 tipos da sonda contra um arquivo meu de `#check @` sem nenhum `open` (112/112, espaços normalizados); os 182 tipos e listas da matriz de A contra a sonda reproduzida (182/182).
- **De inferência:** que os termos de prova de A e de C sejam os mesmos **não** segue de logs iguais. O que tenho é texto de código idêntico e tipos e axiomas iguais.

Das 182 listas, 179 têm o trio e 3 têm {propext, Quot.sound}: `word_translate`, `p_zero_add_e0` e o externo `Tests.T8_plane_empty`. As dos 112 coincidem com o meu build.

**P1–P6**, lidas no enunciado e na prova:

| Ponte | O que diz | Limite |
|---|---|---|
| P1 | imagem de PH = reta de ω | igual ao meu resultado congelado |
| P2 | diagonal conexa de g de plano, em integrais | só para g de **plano** |
| P3 | se T u ≠ PH u e k ≥ 1: 0 < ‖Tᵏu − PH u‖ ≤ qᵏ‖u − PH u‖ | condicional; não exibe tal u; positividade sem taxa inferior |
| P4 | ‖Tᵏ‖ = 1 para todo k | nada diz de ‖Tᵏ − PH‖ por baixo |
| P5 | ‖J Xv‖ = 1 nos sinais | igual ao meu |
| P6 | \|cov\| ≤ ‖T − PH‖ ≤ q | **não** prova cov ≠ 0 |

Nenhuma dessas pontes nem dos 70 testes externos é atribuída a C.

**Incidente do índice.** O `git stash` acidental e a restauração estão registrados. Não afeta a identidade de C: conferi por conta própria que a proposta e C coincidem byte a byte nos quatro caminhos e que a árvore é a prevista.

**Adendo.** Os itens 1 (axiomas em Frontier), 3 (contagem 4/11/11/6/5/5/7/8/5/8 = 70) e 9 (independência da taxa não é transitiva) conferem com os meus dados. O item 7 (estouro na síntese de `T2Space H`) eu havia observado sozinho na primeira passagem.

**O que mudou entre passagens:** nada no parecer. Coincidências de desenho com o construtor: ‖T‖ = 1, ‖JX‖ = 1, a imagem de PH e |cov| ≤ q aparecem nos testes e pontes dele e nos meus. Os meus estavam selados antes da abertura.

## 4. Achados

**Em C: nenhum achado de mérito.**

**Nos documentos do construtor** (redação, gravidade baixa; não tocam o candidato):

- **S-1.** `RELATORIO_70-L.md`, linha 36: "três docstrings (`A2`, `PH_mem_range`, `sub_eq_zero_of_diag`, `norm_pow_T_sub_le_of_PH_eq`)". A lista tem quatro itens e `A2` é título de seção. Falta a quarta docstring alterada, a de **`CovPos`** (`WilsonSignCovarianceBridge.lean`, linha 113; na A, `W70_Frontier.lean`, linha 110). O adendo, linha 44, diz "três docstrings de teoremas", o que é exato para teoremas e cala sobre essa definição. Prova mínima: `02_second_pass/promotion_diffs_A_to_C.txt`. O código é idêntico.
- **S-2.** `RELATORIO_70-L.md`, linhas 17 e 39: "169 Built / 0 Replayed" sem qualificar. Vale para o **projeto**. O log `limpo.log` tem 1.332 Replayed de dependências e 4.599 cabeçalhos de aviso de dependências. Texto sugerido: "169 Built / 0 Replayed do projeto".
- **S-3.** `RELATORIO_70-L.md`, linha 22: "Captura final (`remote_end.txt`) idêntica à inicial". Os arquivos diferem (1.192 B contra 875 B): a inicial lista as execuções 585, 584 e 583; a final, só a 585. Nos itens comuns coincidem. É a mesma ressalva que o próprio adendo, item 10, fez à evidência da A.

**Observações sobre C e sobre a referência** (não são defeitos de enunciado):

- **O-1.** `base/cert585.tsv` lista as cinco linhas de `WilsonReflectedLayers` em ordem lexicográfica de linha (100…103, 99). É propriedade do arquivo de referência; o multiconjunto é igual.
- **O-2.** A instanciação nos sinais exige `open scoped …S68.Foto` (instância com escopo da invariância por inversão). A ponte abre esse escopo.
- **O-3.** No meu contexto, com o Mathlib inteiro importado, a busca de `T2Space H` estoura o limite padrão, e vários lemas de norma de operador pedem argumentos explícitos. C não depende disso. É ergonomia de bancada.
- **O-4.** `T`, `H`, `J` e `ω` colidem com `LocalLimit.T`, `Foto.H`, `S68.J` e `LocalLimit.ω` quando os namespaces são abertos juntos. A própria ponte escreve `S70.T` e `LocalLimit.T`.
- **O-5.** `E` é definicionalmente `Hq`. O isolamento do produto interno apoia-se em a busca de instâncias não abrir um `def`, exatamente como a docstring de `E` diz. Um transporte por igualdade definicional continua possível no nível dos termos.
- **O-6.** Redação: a docstring de `T_eq_zero_of_T_T_eq_zero` (Plane, linha 175) diz "(symmetry alone)". A prova usa também a definitude do produto interno de H. Não usa taxa. Gravidade mínima.

## 5. Matrizes

**Declarações** (`70_QA1_DECLARATION_MATRIX.tsv`, 112 linhas, 11 colunas). Nome qualificado, espécie, módulo, linha da declaração e linha da inspeção em campos distintos, tipo, axiomas do build e do arquivo externo, modalidade mais forte, IDs de evidência e critério.

| Modalidade | Total | Teoremas | Definições e instâncias |
|---|---:|---:|---:|
| rederivada | 31 | 31 | 0 |
| generalizada | 4 | 4 | 0 |
| aplicada | 74 | 56 | 18 |
| só no tipo | 3 | 0 | 3 |
| só lida | 0 | 0 | 0 |

Critério.

- **Rederivada:** resultado meu, nomeado, com o mesmo enunciado, e a sonda de cadeia no mesmo arquivo confirma que a minha prova **não alcança** o teorema de C por nenhum caminho do projeto.
- **Generalizada:** resultado meu mais geral ou mais forte, com a mesma confirmação. São `opNorm_T_le`, `inner_T_sq_self`, `inner_T_sq_self_nonneg` e `sub_eq_zero_of_diag`. Para `inner_T_sq_self_nonneg` a especialização n = 1 não foi compilada à parte.
- **Aplicada**, teorema: a prova é usada num termo meu. **Aplicada**, definição: o corpo é usado.
- **Só no tipo:** só o nome.

As 35 sondas de cadeia deram "não alcançado", sem exceção.

**Exemplos:** 8 anônimos, todos sobre instâncias em `Hq`, que é objeto da 69. Nenhuma das 112 declarações tem um exemplo anônimo como única evidência.

**Testes** (`70_QA1_TEST_MATRIX.tsv`, 331 linhas, 16 colunas): 315 da primeira passagem, prefixo idêntico byte a byte ao congelado, e 16 da segunda. ID estável, arquivo e linha, eixo, natureza, alvo, hipótese variada, enunciado, resultado, axiomas, rastro, log e limites. Esquema uniforme, sem tabulação nem quebra de linha interna, sem célula vazia.

## 6. Veredito

| Eixo | Veredito |
|---|---|
| 1 Objeto e cobertura | PASS NO ESCOPO |
| 2 Portador e métrica | PASS NO ESCOPO |
| 3 Extensão e simetria | PASS NO ESCOPO |
| 4 Constantes e contração | PASS NO ESCOPO |
| 5 Densidade do plano | PASS NO ESCOPO |
| 6 Detector e colisões | PASS NO ESCOPO |
| 7 Ponte de sinais | PASS NO ESCOPO |
| 8 Hipóteses, robustez e alcance | PASS NO ESCOPO |
| Segunda passagem | consistente; S-1, S-2 e S-3 em textos do construtor |
| **Global** | **PASS NO ESCOPO** |

**Escopo.** No regime 0 ≤ β ≤ 1/40000, com a lei local, a invariância por inversão da medida de referência e as duas simetrias do caráter como hipóteses: existe o completamento real H do quociente refletido; o passo estende-se de modo único a um operador autoadjunto T com ‖T‖ ≤ 1; ‖Tⁿ − PH‖ ≤ qⁿ; as leituras de plano são densas; T = PH equivale à anulação da diagonal conexa em todo o plano; colisões não se atrasam em k ≥ 1; e, nos sinais, a diagonal conexa em JX é a covariância de X e Y, nula em β = 0.

**Não se afirma**, nem eu afirmo: T ≠ PH ou cov ≠ 0 para algum β > 0; positividade de T; conclusão espectral; gap físico ou de massa; limite do contínuo.

**Limites desta auditoria.**

- Não é cega; dependências vindas da minha bancada anterior.
- "Rederivada" garante que o alvo não é usado; várias rederivações usam **outros** teoremas de C (por exemplo a densidade, na do detector). Duas seguem a mesma rota de C (`T_ι`, `J_sub`).
- Os controles negativos são exemplos provados. Três são abstratos e dizem o que não realizam; os demais vivem no modelo de sinais em β = 0.
- Falhas de síntese de instância são locais aos imports e variáveis do arquivo.
- Não comparei a topologia quociente de `Hq` com a da norma de `E`.
- Assinatura não autenticada. Remoto não consultado: as leituras remotas do construtor são observações dele.
- Scripts dos pacotes não executados.
- Não verifico a identidade do modelo além do que o ambiente declara.

**HARD STOP em C.** Nada editado no projeto, nenhum commit, remoto, PR, publicação ou repasse; a Pedra 71 não foi iniciada.
