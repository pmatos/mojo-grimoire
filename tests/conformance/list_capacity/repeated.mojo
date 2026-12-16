def main():
    var xs = List[Int]()
    print(xs.capacity())
    for i in range(10):
        xs.append(i)
        print(xs.capacity())
