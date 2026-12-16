def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(12)
    var it = xs.__reversed__()
    xs.append(4)
    for n in it: print(n)
