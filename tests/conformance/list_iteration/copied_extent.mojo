def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(12)
    var it = xs.__iter__()
    var j = it
    xs.append(4)
    it = xs.__iter__()
    for n in j: print(n)
