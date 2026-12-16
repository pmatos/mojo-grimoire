def main():
    var xs: List[Int] = [1, 2, 3]
    var a: List[List[Int]] = [xs^]
    for x in a:
        for y in x.__reversed__(): print(y)
