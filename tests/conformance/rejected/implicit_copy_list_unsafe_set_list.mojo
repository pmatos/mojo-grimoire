def main():
    var xs: List[List[Int]] = [[1], [2, 3]]
    var e: List[Int] = [7, 8, 9]
    xs.unsafe_set(0, e)
