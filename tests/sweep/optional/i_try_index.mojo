def main():
    var xs = List[Int](length=2, fill=5)
    print(xs.try_index(5), xs.try_index(9))
