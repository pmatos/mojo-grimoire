def main():
    var xs: List[Int] = [1, 2, 3]
    var it = xs.__iter__()
    for x in it:
        print(x)
        break
    for x in it:
        print(x)
