def main():
    var a = [1, 2]
    print([a[0], a[1]] == List[Int]())
    print(List[Int]() == [a[0]])
    print([a[0], a[1]] != List[Int]())
    print(List[Int]() != [a[0]])
    print([1, 2] == List[Int](), List[Int]() == [1])
    print([] == List[Int](), List[Int]() == [])
    print([True] == List[Bool](), List[Bool]() == [False])
    print([[1]] == List[List[Int]](), List[List[Int]]() == [[1]])
    print(List[Int]() == List[Int](), List[Int]() != List[Int]())
    var xs: List[Int] = [1]
    print(xs == List[Int](), List[Int]() == xs)
