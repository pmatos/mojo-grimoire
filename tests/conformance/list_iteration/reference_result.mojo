def f(ref xs: List[Int]) -> ref[xs] List[Int]:
    print(7)
    return xs

def main():
    var xs: List[Int] = [1, 2, 3]
    for n in f(xs): print(n)
