def first(xs: List[Int], ref y: Int) -> ref[xs, y] Int:
    for v in xs: return v
    return y

def main():
    var xs: List[Int] = [1, 2, 3]
    var y = 0
    print(first(xs, y))
