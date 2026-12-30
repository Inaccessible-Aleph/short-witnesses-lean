"""Write the review source to stdout with its author, date and repository link removed."""
from pathlib import Path
import re
import sys


def review(s):
    s = re.sub(r' pdfauthor=[^\n]*\n', '', s)
    s = (s[:s.index(r'\author{')] + r'\author{Anonymous submission}' + '\n' +
         r'\date{}' + '\n' + s[s.index(r'\makeatletter'):])
    s = re.sub(r'\\href\{https://github.com/Inaccessible-Aleph/[^}]*\}\{Lean supplement\}',
               'Lean supplement', s)
    if any(k in s.lower() for k in ('jiale tang', 'southern university', 'mail.sustech',
                                     'inaccessible-aleph', 'short-witnesses-lean', '12611255')):
        raise ValueError('Identifying string in review source')
    return s


if __name__ == '__main__':
    path = Path(__file__).resolve().parent.parent / 'main.tex'
    sys.stdout.buffer.write(review(path.read_text(encoding='utf-8')).encode('utf-8'))
