def idt(ref l: List[Int]) -> ref [l] List[Int]:
    return l

def f(mut a: Int, b: Span[Int, _]):
    a = 9
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0], idt(xs)[0:])
