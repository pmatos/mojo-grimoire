def main():
    var xs: List[Array[Int, 2]] = [[1, 2], [3, 4]]
    print(xs[1].__len__(), xs[1].__getitem__(0), xs[0].__contains__(2))
    print(xs[0].unsafe_get(1))
