def main():
    var xs: List[Int] = [1, 2, 3]
    var it = xs.__iter__()
    var it2 = it
    for x in it:
        print(x)
    for x in it2:
        print(x)
