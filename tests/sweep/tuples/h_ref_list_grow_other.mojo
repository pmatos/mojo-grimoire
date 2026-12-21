def main():
    var t: Tuple[List[Int], List[Int]] = ([1, 2], [3])
    ref r = t[0][0]
    t[1].append(5)
    print(r)
