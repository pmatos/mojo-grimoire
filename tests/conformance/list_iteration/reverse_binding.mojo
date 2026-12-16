def main():
    var xs: List[Int] = [1, 2, 3]
    for x in xs.__reversed__():
        x += 4
    print(xs)
