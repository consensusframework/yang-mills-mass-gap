# ERRATA 65-L-C1 — precisões ao RELATÓRIO 65-L e ao ADENDO 65-A-C1

Instância construtora da 65-L (Claude Fable 5.1, ambiente Claude Code; versão de modelo conforme declarada pela sessão, não verificada por outro meio). Data: 2026-12-18 (UTC; as horas nos logs da bancada são UTC). Fita: `00_FITA_65-L-C1.md` do transporte `PEDRA65_PARA_FABLE_65-L-C1.zip` (5.033.397 bytes, SHA-256 `d71e266cc7b353273cf224d6a31708db07de3cb73ae99a51bb53c2dbce476db8`; `MANIFESTO_SHA256.txt` 9/9, cobertura exata). Passagem **só documental e de leitura de logs**: sem Lean, sem novo candidato, sem edição do checkout. **C = `7beefe015f4cec81b0cb653385d5e12acacb77be`** (pai único X = `465911cca8bee600cb3a301a08a70068d2f22e0a`) permanece congelado; `stone65` local continua em C, status limpo, remoto intocado. Os originais foram preservados byte a byte: `ORIGINAIS/` (adendo, relatório, `STONE65L_evidence.zip` 118/118, bundle, diff) coincide com os cinco arquivos que entreguei, o adendo, o bundle e o diff avulsos coincidem com os internos ao ZIP, e `BASE_ORIGINAL/PEDRA65_PARA_FABLE_65-L.zip` coincide com o transporte recebido. Esta errata é emitida só em nome do construtor; nenhum material de outro revisor da 65 foi lido.

## Item 1 · Relatório §4 — leitor de certidões

**Confirmado.** Evidência: `tools/own_reader65.py` (preservado no ZIP) compara os 853 nomes herdados com `zip(inherited, cB)`, isto é, posição a posição na **ordem global** do log; por isso a linha 6 de `state/own_reader.txt` — `same order as baseline: False | same (module, axioms) map: False` — rotula como "mapa" algo que depende da intercalação global entre módulos, que o Lake imprime conforme os módulos terminam (build paralelo). Os dois `False` são preservados como estão; não foram substituídos.

Reconferência nos logs brutos (`logs/build_full_clean.raw.log`, SHA-256 `c70949bc…e3d4`, contra `QA1_64_evidence/build_full_clean.log`, SHA-256 `7b9c4417…be5c`, extraído do `QA1_64_evidence.zip` `c7f9f994…e2c6` de dentro do snapshot autenticado de X), com o comparador do Apêndice A:

| Medida | Resultado |
|---|---|
| nomes herdados presentes | 853/853; 1.017 nomes únicos, nenhum duplicado |
| **posição global** (índice entre as certidões herdadas em cada log) | **268 de 853 nomes em posição diferente** — confirmado, não imposto |
| **mapa** (módulo, linha, lista de axiomas) por nome | idêntico para os 853 |
| **ordem interna** por módulo | idêntica nos 54 módulos que emitem certidões |
| novos | 164, nos cinco módulos (50/36/20/27/31), sem duplicata, histograma 142 triplas / 20 `{propext, Quot.sound}` / 2 vazias |

Distinção registrada: *mapa* = o que cada nome certifica e onde (módulo, linha, axiomas), comparado por nome; *ordem* = sequência de impressão, que só é estável **dentro** de cada módulo (ordem dos comandos no fonte) e não entre módulos; *leitura dos blocos de aviso* = comparação de **multiconjunto** dos 114 blocos `warning:` com caminho `LatticeGauge/`, também independente da ordem (e, nos dois leitores, idêntica: 114 = 114, 0 nos cinco módulos novos). Não se exige ordem global entre módulos.

Rastreabilidade dos derivados (declaração honesta): o comparador que produziu `state/own_reader_map.txt` foi executado como script embutido na linha de comando (heredoc) e **não foi preservado como arquivo** no ZIP; o mesmo vale para os geradores de `state/mapa_clean.tsv`, `state/avisos_clean.json` e `state/body_identity.txt`. Esses quatro derivados estão no ZIP, mas sem o gerador ao lado; não os apresento como recuperados. O Apêndice A traz, reproduzível, o comparador usado **nesta** passagem, que cobre mapa, ordem interna e posições globais; `tools/own_reader65.py`, `tools/finish65.sh`, `tools/matrix_AL.py` e `tools/promote65.py` estão preservados. Nenhum arquivo antigo foi substituído.

**Escopo/efeito**: documental; o controle da coordenação (`conferir65.py limpo`, PASS 140/0; 114 blocos; 1017 = 853 + 164, que compara posições por módulo/linha e mapas) já era a leitura correta; o §4 do relatório deve ser lido com esta errata.

## Item 2 · Proveniência

**Confirmado.** (a) A primeira linha de `logs/build_directed.log` diz `tree=465911cc…`: o valor é `git rev-parse HEAD` no momento do build dirigido, isto é, o **commit de base X**, não uma árvore Git nem o SHA do candidato (C ainda não existia); o rótulo `tree=` está errado. (b) O build dirigido é dos cinco módulos (`lake build` dos cinco alvos). (c) O `lake build` integral iniciado por engano no diretório de trabalho e interrompido em segundos **continua só declarado** (§6 do relatório): seu log foi descartado e não há evidência dele além da declaração; o único rebuild limpo válido é `logs/build_full_clean.raw.log` (wrapper com rc=0, 715 s). (d) O "estado final do remoto" do §5 cobre apenas o que foi lido: `refs/heads/main` e `refs/heads/stone65*` antes e depois do commit (`git/remote_precommit.txt`, `git/remote_postcommit.txt`), mais, no início, tag `zenodo-v64`, Release, PRs abertos e run 546; não há inventário remoto mais amplo. (e) O D-1 da QA1 (atualização do README) é tarefa normal da futura consolidação documental, não desta fita nem da 65-L.

**Escopo/efeito**: documental; nenhum objeto muda.

## Item 3 · ADENDO 65-A-C1 §C1.2

**Confirmado.** Pelos tipos impressos (`MATRIZ_65A.json`): 19 nomes contêm `StandardBorelSpace`, dos quais **17 no núcleo**, todos como **binder** `[StandardBorelSpace G]` (`exists_code`, `cover_of_standardBorel`, `hasLocalLaw_muInf`, `muInf_isProbabilityMeasure`, `muInf_local`, `muInf_local_toReal`, `isProjectiveLimit_muInf`, `existsUnique_measure`, `eq_muInf_of_hasLocalLaw`, `muInf_map_T`, `muInf_preimage_T`, `integrable_muInf`, `integral_muInf`, `integral_muInf_const`, `integral_muInf_const_eq`, `integral_muInf_ind`, `integral_muInf_fZ_corr`), e **2 nos testes**: `Tests.T9_invariance` (binder) e `Tests.Sign.instStandardBorelSpaceSign`, cujo tipo é a **conclusão** `StandardBorelSpace ℤˣ` — ele **fornece** a instância, não a assume. Contagem de binders: 18; conclusões: 1.

Frase a corrigir no adendo (C1.2): onde se lê que `muInf_map_T` "usa a unicidade e portanto a existência boreliana padrão", leia-se: a unicidade entre soluções dadas (`HasLocalLaw.unique`) **não** precisa de `StandardBorelSpace`; na prova de `muInf_map_T` a hipótese serve para **dispor da lei local da medida construída** (`hasLocalLaw_muInf`, via `cover_of_standardBorel`), e então `HasLocalLaw.map_T` + `HasLocalLaw.unique` fecham; a ponte P1 (`Check65.by_code`) mostra a mesma conclusão para `lam` pela via do código, sem instância boreliana. Distinção: `muInf` (definição, sem a hipótese); `existsUnique_of_code` (existência e unicidade sob `Code G`); `existsUnique_measure` (idem sob `[StandardBorelSpace G]`); `HasLocalLaw.map_T` (a imagem direta por `T v` de qualquer medida com a lei local tem a lei local; sem a hipótese); `muInf_map_T` (igualdade para `muInf`; com a hipótese, pelo motivo acima).

**Escopo/efeito**: documental; os tipos e as provas não mudam.

## Item 4 · D-1 editorial proposto (nome interno da coordenação; distinto do D-1 do README)

**Confirmado e concordo com o texto.** Verificado em arquivos temporários extraídos dos blobs de C (`git show C:<path>`), nunca no checkout: os blobs, bytes e SHA-256 de `LocalMeasureExtension.lean` (`9f372ed5…`, 15.356, `48af7e43…`) e `LocalCoverCompactness.lean` (`6d62cf03…`, 12.097, `667156dc…`) coincidem com `BLOBS.tsv`; o patch aplica limpo (`patch --dry-run` e aplicação em cópia) e produz exatamente os blobs propostos (`71525286…`, 15.333 bytes, `03e0008f…`; `7edeb905…`, 12.115 bytes, `92fd1353…`). Mudam **só três linhas de comentário** (cabeçalho do módulo II, linha 31; cabeçalho e docstring de `exists_code` no módulo III, linhas 25 e 202); o código sem comentários é idêntico, o número de linhas de cada arquivo é o mesmo (303 e 247), as declarações e os 56 `#print axioms` ficam nas mesmas linhas.

Mérito do texto: (i) `Cover` não é hipótese de `lam` — `lam` é definida para todo `G` — e **cinco** lemas condicionais recebem `hC : Cover` (`one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`, `isProjectiveLimit_lam`; `cover_iff_exists_projectiveLimit` não recebe); a frase original "`Cover` is not assumed anywhere in this module" era imprecisa e a proposta a corrige. (ii) `exists_code` recebe `g₀ : G`: uma aplicação total `r : Bits → G` não existe para `G` vazio, e nos usos o grupo fornece `1`; "nonempty standard Borel space" é a descrição exata.

Uma mudança de bytes muda os blobs: a proposta **não pertence a C** e **não foi aplicada**. Eventual aplicação só em etapa futura separada, após a integração de C e nova autorização.

## Apêndice A · comparador reproduzível usado nesta passagem

Entrada: o log limpo da 65-L e o ZIP da v64 (`yang-mills-mass-gap-zenodo-v64.zip`, SHA-256 `18047fc7…9471`), de onde se extrai o baseline QA1-64. Saída: as cinco medidas do Item 1. Python 3.10+, biblioteca padrão, a executar com `python3 -I`.

```python
import re,sys,zipfile,io,hashlib
from collections import Counter,defaultdict
LOG,V=sys.argv[1:3]
def norm(s): return re.sub(r'\x1b\[[0-9;]*m','',s.replace('\r',''))
def certs(s):
    out=[]; L=s.split('\n'); i=0
    while i<len(L):
        l=L[i]
        m=re.match(r"^(?:info: (?:\./)*(?:Phase3/)?LatticeGauge/(\w+)\.lean:(\d+):0: )?'(.+)' does not depend on any axioms\s*$",l)
        if m: out.append((m.group(3),m.group(1),int(m.group(2)),())); i+=1; continue
        m=re.match(r"^(?:info: (?:\./)*(?:Phase3/)?LatticeGauge/(\w+)\.lean:(\d+):0: )?'(.+)' depends on axioms: \[(.*)$",l)
        if m:
            rest=m.group(4); j=i+1
            while ']' not in rest and j<len(L): rest+=' '+L[j].strip(); j+=1
            out.append((m.group(3),m.group(1),int(m.group(2)),
                tuple(sorted(x.strip() for x in rest[:rest.index(']')].split(',') if x.strip())))); i=j; continue
        i+=1
    return out
with zipfile.ZipFile(V) as z:
    q=z.read('yang-mills-mass-gap-zenodo-v64/docs/audits/stone64/packages/QA1_64_evidence.zip')
with zipfile.ZipFile(io.BytesIO(q)) as z: raw=z.read('QA1_64_evidence/build_full_clean.log')
print('baseline log sha256',hashlib.sha256(raw).hexdigest())
B=certs(norm(raw.decode('utf-8','replace'))); S=certs(norm(open(LOG,encoding='utf-8',errors='replace').read()))
mB={c[0]:c[1:] for c in B}; mS={c[0]:c[1:] for c in S}
inh=[c for c in S if c[0] in mB]; posB={c[0]:i for i,c in enumerate(B)}; posS={c[0]:i for i,c in enumerate(inh)}
print('certs',len(B),len(S),'unique',len(mS),'duplicates',[n for n,k in Counter(c[0] for c in S).items() if k>1])
print('inherited',len(inh),'| global position differs for',sum(1 for n in posB if posS[n]!=posB[n]),'names')
print('(module,line,axioms) identical for all inherited:',all(mS[n]==mB[n] for n in mB))
byB=defaultdict(list); byS=defaultdict(list)
for c in B: byB[c[1]].append(c[0])
for c in inh: byS[c[1]].append(c[0])
print('per-module internal order identical in',sum(1 for m in byB if byB[m]==byS[m]),'of',len(byB),'modules')
new=[c for c in S if c[0] not in mB]; print('new',len(new),Counter(c[1] for c in new),Counter(c[3] for c in new))
```

Resultado obtido nesta passagem: `certs 853 1017 unique 1017 duplicates []`; `inherited 853 | global position differs for 268 names`; `(module,line,axioms) identical for all inherited: True`; `per-module internal order identical in 54 of 54 modules`; `new 164 {LocalWindowMarginals: 50, LocalMeasureExtension: 36, LocalIntegralRepresentation: 31, LocalInfiniteMeasure: 27, LocalCoverCompactness: 20} {tripla: 142, (propext, Quot.sound): 20, (): 2}`.

## Fechamento

Nenhuma objeção de mérito surgiu: os quatro itens são precisões documentais e uma proposta editorial de três linhas de comentário, não aplicada. C permanece congelado; não editei candidato, commit, remoto, documentos da árvore ou o adendo original. Não está autorizada a 65-P. **HARD STOP em C.**
