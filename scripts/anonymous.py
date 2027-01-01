"""Write the anonymous source to stdout with its author, date and repository link removed."""
from pathlib import Path
import re
import sys


SIGNED = r"""Use the supplement packaged with this edition. The project is hosted at
\par\centerline{\href{https://github.com/Inaccessible-Aleph/short-witnesses-lean}{Lean supplement}\quad (branch \href{https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/short-witnesses}{\code{short-witnesses}})}
\noindent With Git, Python 3.10 or later and elan, run the following from the matching archive root."""
ANONYMOUS = r"""Extract the supplement. It contains three directories.
\par\centerline{\code{lean/}\qquad\code{results/}\qquad\code{scripts/}}
\noindent With Git, Python 3.10 or later and elan, run the following from the archive root."""


def anonymous(s):
    s = re.sub(r' pdfauthor=[^\n]*\n', '', s)
    s = (s[:s.index(r'\author{')] + r'\author{Anonymous submission}' + '\n' +
         r'\date{}' + '\n' + s[s.index(r'\makeatletter'):])
    if s.count(SIGNED) != 1:
        raise ValueError('Expected one repository paragraph')
    s = s.replace(SIGNED, ANONYMOUS)
    if any(k in s.lower() for k in ('jiale tang', 'southern university', 'mail.sustech',
                                     'inaccessible-aleph', 'short-witnesses-lean', '12611255')):
        raise ValueError('Identifying string in anonymous source')
    return s


def anonymous_entropy(s):
    s = re.sub(r'pdfauthor=\{[^}]*\}', 'pdfauthor={}', s)
    s = re.sub(r'\\(author|date)\{[^}]*\}', lambda m: chr(92) + m[1] + '{}', s)
    if any(k in s.lower() for k in ('jiale tang', 'sustech', 'inaccessible-aleph')):
        raise ValueError('Identifying string in technical appendix')
    return s


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--entropy', action='store_true', help='Write the anonymous technical appendix')
    args = parser.parse_args()
    filename, convert = ('entropy.tex', anonymous_entropy) if args.entropy else ('main.tex', anonymous)
    path = Path(__file__).resolve().parent.parent / filename
    sys.stdout.buffer.write(convert(path.read_text(encoding='utf-8')).encode('utf-8'))
