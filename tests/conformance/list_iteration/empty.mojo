def main():
    var xs: List[Int] = [1, 2, 3]
    xs.clear()
    for a in xs: print(a)
    for a in xs.__reversed__(): print(a)
    print(0)
