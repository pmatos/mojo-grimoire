def idt(ref l: List[Int]) -> ref [l] List[Int]:
    return l

def main():
    var xs: List[Int] = [1, 2, 3]
    xs.extend(idt(xs)[0:])
    print(xs)
