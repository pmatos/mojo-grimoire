def main():
    var l: List[Array[Int, 2]] = [[1, 0], [0, 1]]
    print(l[0].unsafe_get(l[1][0]))
