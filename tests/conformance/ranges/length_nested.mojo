def main():
    var r = range(3)
    print(len(range(len(r), r.__len__() + 3)))
    var sizes: List[Int] = [len(r), r.__len__(), len(range(-7))]
    print(sizes, len(sizes))
