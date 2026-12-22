def idt(ref l: List[Int]) -> ref [l] List[Int]:
    return l

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = idt(xs)[0:]
    xs.append(4)
    print(a)
