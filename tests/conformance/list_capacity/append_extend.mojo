def main():
    var xs: List[Int] = [1, 2, 3]
    xs.append(1)
    print(xs.capacity())
    xs.extend([1, 2, 3, 4, 5])
    print(xs.capacity())
