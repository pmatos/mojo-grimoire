def pop(mut l: List[Int]) -> Int:
    l = [0]
    return 0

def main():
    var xs: List[Int] = [1, 2]
    var ys: List[Int] = [0, 0]
    xs[0][ys[pop(xs)]] += 1
    print(xs)
