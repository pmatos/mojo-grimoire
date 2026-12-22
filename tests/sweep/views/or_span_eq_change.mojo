def ch(mut x: Int) -> Int:
    x = 77
    return 1

def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[1:2] == [ch(xs[1])])
