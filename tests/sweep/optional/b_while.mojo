def main():
    var o: Optional[Int] = 3
    while o:
        print("in", o.value())
        if o.value() == 1:
            o = None
        else:
            o = o.value() - 1
    print("e")
