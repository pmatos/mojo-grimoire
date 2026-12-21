def pick(ref a: List[Int], i: Int) -> ref[a[i]] Int:
    return a[i]


def main():
    var xs: List[Int] = [1, 2]
    pick(i=1, a=xs) = 7
    pick(i=0, a=xs) += 7
    print(xs)
