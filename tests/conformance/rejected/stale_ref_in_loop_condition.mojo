def grow(mut xs: List[Int]) -> Bool:
    xs.append(1)
    return len(xs) < 4


def main():
    var xs: List[Int] = [5]
    ref head = xs[0]
    var i = 0
    while head > 0 and grow(xs):
        i += 1
    print(i)
