def idt(ref l: List[Int]) -> ref [l] List[Int]:
    return l

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    idt(xs).append(4)
    print(a)
