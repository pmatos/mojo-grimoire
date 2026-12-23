def idl(ref x: List[Int]) -> ref [x] List[Int]:
    return x

def main():
    var xs: List[Int] = [1, 2]
    print(len(idl(xs^)), len(xs))
