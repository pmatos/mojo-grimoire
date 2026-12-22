def ch(mut n: Int) -> Int:
    n += 1
    return n

def main():
    var xs: List[Int] = [1, 2, 3]
    var i = 0
    print(xs[ch(i):i + 2])
