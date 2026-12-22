def idt(ref l: List[Int]) -> ref [l] List[Int]:
    return l

def main():
    var xs: List[Int] = [1, 2, 3]
    print(idt(xs)[0:], idt(xs)[1:])
