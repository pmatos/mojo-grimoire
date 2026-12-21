def main():
    var o: Optional[List[Int]] = [1, 2]
    o.value().append(3)
    print(o.value()[2], len(o.value()))
