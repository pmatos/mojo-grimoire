def main():
    var xs: List[Int] = [1, 2, 3]
    xs.__iter__()
    xs.__reversed__()
    for x in xs:
        print(x)
    for x in xs.__iter__():
        print(x)
    for x in xs.__reversed__():
        print(x)
