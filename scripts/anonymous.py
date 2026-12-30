"""Write the anonymous source to stdout with its author, date and repository link removed."""
from pathlib import Path
import re
import sys


SIGNED = r"""With Git, Python 3.10 or later and elan, clone the repository
\par\centerline{\url{https://github.com/Inaccessible-Aleph/short-witnesses-lean}}
\noindent and check out branch \href{https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/short-witnesses}{\code{short-witnesses}}. From the project root run"""
ANONYMOUS = r"""Extract the supplementary archive. The project root is the
directory containing \code{lean/} and \code{scripts/}.
With Git, Python 3.10 or later and elan, run from the project root"""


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


if __name__ == '__main__':
    path = Path(__file__).resolve().parent.parent / 'main.tex'
    sys.stdout.buffer.write(anonymous(path.read_text(encoding='utf-8')).encode('utf-8'))
