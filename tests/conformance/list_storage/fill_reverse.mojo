def main():
    var xs: List[Int] = [1, 2]
    xs._unchecked_grow(4, 8)
    for a in xs.__reversed__():
        print(a)
