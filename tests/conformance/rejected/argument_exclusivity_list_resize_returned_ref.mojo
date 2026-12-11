def same(ref x: Int) -> ref [x] Int:
    return x

def main():
    var xs: List[Int] = [1, 2]
    xs.resize(3, same(xs[0]))
    print(len(xs), xs[2])
